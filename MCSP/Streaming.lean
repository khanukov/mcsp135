import MCSP.Queries
namespace MCSP.Streaming
open Program

theorem wordsND (L : Nat) : (words L).Nodup := by
  induction L with
  | zero => simp [words,tuples]
  | succ L ih =>
    have e : words (L+1) = (words L).map (false :: ·) ++ (words L).map (true :: ·) := by
      simp [words,tuples]
    rw [e,List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    exact ⟨ih.imp (by simp),ih.imp (by simp),by simp⟩

abbrev Errors := List Point
def space (n s : Nat) : Errors → List Bits
  | [] => poolOf n s
  | (i,b)::es => (space n s es).filter (fun c => circuit n s c i == b)

theorem sub (n s : Nat) (es : Errors) : (space n s es).Sublist (words (size n s)) := by
  induction es with
  | nil => exact List.filter_sublist
  | cons p es ih => exact List.filter_sublist.trans ih

def inst (n s : Nat) (es : Errors) : Instance :=
  ⟨n,size n s,space n s es,circuit n s⟩

def rounds (n s : Nat) := (tDim n (size n s)*size n s+1).log2 + 1
def price (n s : Nat) := 1 + (rounds n s + K n*size n s)

-- Each stored entry is an exception and the packed predictor preceding it.
abbrev History := List (Nat × Bool × Bits)
def errors (h : History) : Errors := h.map (fun x => (x.1,x.2.1))
def predAt (n s : Nat) (x : Bits) :=
  vote ((chunks (size n s) x (K n)).map (circuit n s))

def read (n s : Nat) : History → Bits → Table
  | [], x, j => predAt n s x j
  | (i,b,y)::hs, x, j =>
    if j < i then read n s hs y j else if j = i then b else predAt n s x j

def before (i : Nat) (h : History) := ∀ e ∈ h, e.1 < i

theorem active (n s i : Nat) (h : History) (x : Bits) (lt : before i h) :
    read n s h x i = predAt n s x i := by
  cases h with
  | nil => rfl
  | cons e h =>
    have l := lt e (by simp)
    rcases e with ⟨j,b,y⟩
    simp at l
    rw [read,if_neg (by omega),if_neg (by omega)]

inductive Query where
  | live (es : Errors)
  | build (es : Errors) (q : Instance.Query)
  | finish (h : History) (x p : Bits)

def exactCode (n s : Nat) (h : History) (x c : Bits) :=
  valid n s c = true ∧ ∀ i < 2^n, circuit n s c i = read n s h x i

def meaning (n s : Nat) : Query → Prop
  | .live es => 0 < (space n s es).length
  | .build es q => (inst n s es).meaning q
  | .finish h x p => ∃ z, exactCode n s h x (p++z)

noncomputable def truth (n s : Nat) (q : Query) : Bool := by
  classical
  exact decide (meaning n s q)
theorem truthIff (n s : Nat) (q : Query) :
    truth n s q = true ↔ meaning n s q := by classical simp [truth]

def liftQ (es : Errors) : Program Instance.Query Bits → Program Query Bits
  | .done x => .done x
  | .ask q f => .ask (.build es q) (fun b => liftQ es (f b))

theorem liftSpec (n s : Nat) (es : Errors) (p : Program Instance.Query Bits) :
    runQ (truth n s) (liftQ es p) = runQ (inst n s es).truth p ∧
    calls (truth n s) (liftQ es p) = calls (inst n s es).truth p := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask q f ih =>
    have eq : truth n s (.build es q) = (inst n s es).truth q := by
      apply Bool.eq_iff_iff.mpr
      rw [truthIff,Instance.truthIff]; rfl
    simp only [liftQ,runQ,calls,eq]
    exact ⟨(ih _).1,congrArg Nat.succ (ih _).2⟩

def buildQ (n s : Nat) (es : Errors) :=
  liftQ es ((inst n s es).program (rounds n s))

def good (n s : Nat) (es : Errors) (x : Bits) :=
  ∀ i < 2^n, ∀ b, predAt n s x i ≠ b →
    4*(space n s ((i,b)::es)).length ≤ 3*(space n s es).length

theorem phase (n s : Nat) (es : Errors) (pos : 0 < (space n s es).length) :
    calls (truth n s) (buildQ n s es) = rounds n s + K n*size n s ∧
    good n s es (runQ (truth n s) (buildQ n s es)) := by
  have w := sub n s es
  have len := w.length_le
  rw [wordCount] at len
  obtain ⟨c,k,_,_,g⟩ := (inst n s es).programSpec
    (fun v hv => (wordMem _ _).mp (w.subset hv)) (List.Nodup.sublist w (wordsND _))
    len pos (rounds n s) Nat.lt_log2_self
  rw [buildQ,(liftSpec _ _ _ _).1,(liftSpec _ _ _ _).2]
  refine ⟨c,fun i hi b wrong => ?_⟩
  specialize g i hi b wrong
  rw [keep,List.filter_map,List.length_map] at g
  exact g

def finish (n s : Nat) (h : History) (x : Bits) : Program Query (Option Bits) :=
  .ask (.finish h x []) fun b => if b then
    chain (recover (Query.finish h x) [] (size n s)) (fun c => .done (some c))
    else .done none

def result (P : Bits → Prop) : Option Bits → Prop
  | some c => P c
  | none => ∀ c, ¬ P c

theorem finishSpec (n s : Nat) (h : History) (x : Bits) :
    calls (truth n s) (finish n s h x) ≤ size n s+1 ∧
    result (exactCode n s h x) (runQ (truth n s) (finish n s h x)) := by
  have len (c : Bits) (ok : exactCode n s h x c) : c.length = size n s :=
    (wordMem _ _).mp ((List.mem_filter.mp (show c ∈ (words (size n s)).filter (valid n s) from (inPool _ _ _).mpr ok.1)).1)
  simp only [finish,calls,runQ]
  split
  · rename_i live
    obtain ⟨z,hz⟩ := (truthIff _ _ _).mp live
    rw [chainCalls,chainRun,recoverCalls,calls,runQ,result]
    refine ⟨by omega,recoverSpec _ _ _ _ _ ⟨z,len z hz,hz⟩ ?_⟩
    intro p j eq
    rw [truthIff,meaning]
    constructor
    · rintro ⟨u,hu⟩
      have l := len _ hu
      simp at eq l
      exact ⟨u,by omega,hu⟩
    · rintro ⟨u,_,hu⟩
      exact ⟨u,hu⟩
  · rename_i dead
    exact ⟨by simp [calls],fun c hc => dead ((truthIff _ _ _).mpr ⟨c,hc⟩)⟩

def restart (n s : Nat) (h : History) (f : Bits → Program Query (Option Bits)) :=
  Program.ask (.live (errors h)) fun b => if b then chain (buildQ n s (errors h)) f else .done none

def stream (n s i : Nat) (h : History) (x : Bits) : Bits → Program Query (Option Bits)
  | [] => finish n s h x
  | b::bs =>
    if predAt n s x i = b then stream n s (i+1) h x bs
    else restart n s ((i,b,x)::h) (fun y => stream n s (i+1) ((i,b,x)::h) y bs)

def target (n s i : Nat) (h : History) (x bs c : Bits) :=
  valid n s c = true ∧ (∀ j < i, circuit n s c j = read n s h x j) ∧
  ∀ j (hj : j < bs.length), circuit n s c (i+j) = bs[j]

def consistent (n s i : Nat) (h : History) (x : Bits) :=
  ∀ c, valid n s c = true → (∀ j < i, circuit n s c j = read n s h x j) →
    c ∈ space n s (errors h)

theorem targetStep (n s i : Nat) (h g : History) (x y bs c : Bits) (b : Bool)
    (past : ∀ j < i, read n s g y j = read n s h x j)
    (now : read n s g y i = b) :
    target n s (i+1) g y bs c ↔ target n s i h x (b::bs) c := by
  constructor
  · rintro ⟨v,p,q⟩
    refine ⟨v,fun j hj => (p j (by omega)).trans (past j hj),?_⟩
    intro j hj
    cases j with
    | zero => exact (p i (by omega)).trans now
    | succ j =>
      rw [List.getElem_cons_succ,show i+j.succ = i+1+j by omega]
      exact q j (by simpa using hj)
  · rintro ⟨v,p,q⟩
    refine ⟨v,?_,?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j; rw [now]; exact q 0 (by simp)
      · rw [past j (by omega)]; exact p j (by omega)
    · intro j hj
      rw [show i+1+j = i+j.succ by omega]
      exact q _ (by simpa using hj)

theorem resultIff {P Q : Bits → Prop} (h : ∀ c, P c ↔ Q c) (v : Option Bits) :
    result P v → result Q v := by
  cases v with
  | none => exact fun f c hc => f c ((h c).mpr hc)
  | some c => exact (h c).mp

theorem streamSpec (n s : Nat) (bs : Bits) (i k : Nat) (h : History) (x : Bits)
    (len : i+bs.length = 2^n) (lt : before i h) (con : consistent n s i h x)
    (g : good n s (errors h) x) (pos : 0 < (space n s (errors h)).length)
    (budget : 3^k * (space n s (errors h)).length < 4^k) :
    calls (truth n s) (stream n s i h x bs) ≤ k*price n s + (size n s+1) ∧
    result (target n s i h x bs) (runQ (truth n s) (stream n s i h x bs)) := by
  induction bs generalizing i k h x with
  | nil =>
    simp at len
    obtain ⟨c,r⟩ := finishSpec n s h x
    rw [stream]
    exact ⟨by omega,resultIff (by intro a; simp [target,exactCode,len]) _ r⟩
  | cons b bs ih =>
    rw [List.length_cons] at len
    have next : i+1+bs.length = 2^n := by omega
    have old : before (i+1) h := fun e he => Nat.lt_succ_of_lt (lt e he)
    rw [stream]
    split
    · rename_i right
      have con' : consistent n s (i+1) h x :=
        fun c v p => con c v (fun j hj => p j (by omega))
      obtain ⟨cost,ok⟩ := ih _ _ _ _ next old con' g pos budget
      exact ⟨cost,resultIff (fun c => targetStep _ _ _ _ _ _ _ _ c b
        (fun _ _ => rfl) ((active _ _ _ _ _ lt).trans right)) _ ok⟩
    · rename_i wrong
      cases k with
      | zero => rw [Nat.pow_zero,Nat.one_mul] at budget; omega
      | succ k =>
        let hs : History := (i,b,x)::h
        have l : before (i+1) hs := by
          intro e he
          rcases List.mem_cons.mp he with e|e
          · subst_vars; simp
          · exact old _ e
        have mem (c : Bits) (z : c ∈ space n s (errors h)) (eq : circuit n s c i = b) :
            c ∈ space n s (errors hs) := List.mem_filter.mpr ⟨z,by simpa using eq⟩
        have lower : 3^k*(space n s (errors hs)).length < 4^k := by
          have le := Nat.mul_le_mul_left (3^k) (g i (by omega) b wrong)
          change 3^k * (4 * (space n s (errors hs)).length) ≤ _ at le
          rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (4^k)] at budget
          rw [← Nat.mul_assoc,Nat.mul_comm (3^k) 4,Nat.mul_assoc] at le
          omega
        simp only [restart,calls,runQ]
        split
        · rename_i alive
          have p : 0 < (space n s (errors hs)).length := (truthIff _ _ _).mp alive
          obtain ⟨cost,g'⟩ := phase n s (errors hs) p
          let y := runQ (truth n s) (buildQ n s (errors hs))
          have past (j : Nat) (hj : j < i) : read n s hs y j = read n s h x j := by
            simp [hs,read,hj]
          have now : read n s hs y i = b := by simp [hs,read]
          have con' : consistent n s (i+1) hs y := by
            intro c v q
            exact mem c (con c v (fun j hj => (q j (by omega)).trans (past j hj)))
              ((q i (by omega)).trans now)
          obtain ⟨t,r⟩ := ih _ _ _ _ next l con' g' p lower
          rw [chainCalls,chainRun,Nat.succ_mul]
          refine ⟨?_,resultIff (fun c => targetStep _ _ _ _ _ _ _ _ c b past now) _ r⟩
          change calls _ (buildQ n s (errors hs)) + calls _ (stream n s (i+1) hs y bs) + 1 ≤ _
          rw [cost]
          unfold price at *
          omega
        · rename_i dead
          refine ⟨by rw [calls]; omega,?_⟩
          intro c hc
          obtain ⟨v,p,q⟩ := hc
          have m := mem c (con c v p) (q 0 (by simp))
          exact dead ((truthIff _ _ _).mpr (List.length_pos_iff.mpr (List.ne_nil_of_mem m)))

def algorithm (n s : Nat) (bs : Bits) :=
  restart n s [] (fun x => stream n s 0 [] x bs)

theorem streamingMCSP (n s : Nat) (bs : Bits) (length : bs.length = 2^n) :
    calls (truth n s) (algorithm n s bs) ≤ (3*size n s+1)*price n s + (size n s+1) ∧
    result (solves n s bs) (runQ (truth n s) (algorithm n s bs)) := by
  have pos : 0 < (space n s (errors [])).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem ((inPool _ _ _).mpr (constantValid n s)))
  have live : truth n s (.live (errors [])) = true := (truthIff _ _ _).mpr pos
  have bound : 3^(3*size n s)*(space n s (errors [])).length < 4^(3*size n s) := by
    have le := (sub n s (errors [])).length_le
    rw [wordCount] at le
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) ?_
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    apply Nat.pow_lt_pow_left (by decide)
    unfold size width; omega
  obtain ⟨cost,g⟩ := phase n s (errors []) pos
  obtain ⟨t,r⟩ := streamSpec n s bs 0 _ [] _ (by simpa) (by simp [before])
    (fun c v _ => (inPool _ _ _).mpr v) g pos bound
  simp only [algorithm,restart,calls,runQ,live,if_true,chainCalls,chainRun,cost]
  constructor
  · rw [Nat.succ_mul]; unfold price at *; omega
  · apply resultIff _ _ r
    intro c
    rw [solution,inPool]
    simp [target,agrees]

#print axioms streamingMCSP
end MCSP.Streaming
