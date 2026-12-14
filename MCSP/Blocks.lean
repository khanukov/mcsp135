import MCSP.Codec
namespace MCSP.Binary
open Streaming Program

theorem vecOK {α : Type} (a : Format α) (xs : List α) (k : Nat) (v : List α)
    (h : ∀ x, a.ok x ↔ x ∈ v) : (vec k a).ok xs ↔ xs ∈ tuples v k := by
  rw [memTuples]
  simp only [vec,h]

def mats (n s k : Nat) := vec (count n s) (vec k (raw (dim n s)))
def counter (n s : Nat) :=
  both (address n) (both (raw (dim n s)) (vec (count n s) (raw (dim n s))))

theorem matsOK (n s k : Nat) (ms : List Matrix) :
    (mats n s k).ok ms ↔ ms ∈ tuples (tuples (words (dim n s)) k) (count n s) :=
  vecOK _ _ _ _ (fun _ => vecOK _ _ _ _ (by intro x; rw [rawOK,wordMem]))

theorem ctrOK (n s i : Nat) (x : Bits) (ys : List Bits) :
    (counter n s).ok (i,x,ys) ↔ i < 2^n ∧ x ∈ words (dim n s) ∧
      ys ∈ tuples (words (dim n s)) (count n s) := by
  apply and_congr Iff.rfl
  exact and_congr (by change (raw _).ok x ↔ _; rw [rawOK,wordMem])
    (vecOK _ _ _ _ (by intro y; rw [rawOK,wordMem]))

def judge (n s : Nat) (es : Errors) (p z : Bits) (ms : List Matrix)
    (u : Nat × Bits × List Bits) :=
  p.isPrefixOf z && (chunks (size n s) z (K n)).all (consistentCode n s es) &&
    matrixTest n s es z ms u.1 u.2.1 u.2.2

theorem validPanel (n s : Nat) (es : Errors) (k : Nat) (p : Bits) :
    (∃ w, (both (panel n s) (mats n s k)).ok w ∧
       ∀ u, (counter n s).ok u → judge n s es p w.1 w.2 u = true) ↔
      ∃ z ∈ words (K n * size n s), p <+: z ∧ bounded n s es k z := by
  constructor
  · rintro ⟨⟨z,ms⟩,⟨hz,hm⟩,h⟩
    have v := h _ ((counter n s).sound [])
    simp only [judge,Bool.and_eq_true] at v
    refine ⟨z,(wordMem _ _).mpr ((rawOK _ _).mp hz),List.isPrefixOf_iff_prefix.mp v.1.1,
      v.1.2,ms,(matsOK _ _ _ _).mp hm,?_⟩
    intro i hi x hx ys hy
    exact (Bool.and_eq_true _ _ |>.mp (h (i,x,ys) ((ctrOK _ _ _ _ _).mpr ⟨hi,hx,hy⟩))).2
  · rintro ⟨z,hz,hp,ha,ms,hm,h⟩
    refine ⟨(z,ms),⟨(rawOK _ _).mpr ((wordMem _ _).mp hz),(matsOK _ _ _ _).mpr hm⟩,?_⟩
    rintro ⟨i,x,ys⟩ u
    obtain ⟨hi,hx,hy⟩ := (ctrOK _ _ _ _ _).mp u
    simp only [judge,Bool.and_eq_true]
    exact ⟨⟨List.isPrefixOf_iff_prefix.mpr hp,ha⟩,h i hi x hx ys hy⟩

def rangeWitness (n s j : Nat) :=
  dep (small j) (fun k => both (panel n s) (mats n s k))
    ((both (panel n s) (mats n s j)).cap)
    (by
      intro k h
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)) _)

def question (n s : Nat) : Query → Block
  | .live es => compile (raw (size n s)) bit fun c _ => consistentCode n s es c
  | .build es (.below j) =>
    compile (rangeWitness n s j) (counter n s) fun w u => judge n s es [] w.2.1 w.2.2 u
  | .build es (.prefixQ k p) =>
    compile (both (panel n s) (mats n s k)) (counter n s) fun w u => judge n s es p w.1 w.2 u
  | .finish h x p =>
    compile (raw (size n s)) (address n) fun c i =>
      p.isPrefixOf c && valid n s c && (circuit n s c i == read n s h x i)

theorem blocksCorrect (n s : Nat) (q : Query) :
    answerBlock (question n s q) = finiteTruth n s q := by
  apply Bool.eq_iff_iff.mpr
  cases q with
  | live es =>
    rw [question,compiled,finiteTruth,List.any_eq_true]
    simp [rawOK,wordMem,bit]
  | build es q =>
    cases q with
    | below j =>
      rw [question,compiled,finiteTruth,List.any_eq_true]
      constructor
      · rintro ⟨⟨k,w⟩,⟨hk,hw⟩,hu⟩
        obtain ⟨z,hz,_,a⟩ := (validPanel n s es k []).mp ⟨w,hw,hu⟩
        exact ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),
          List.any_eq_true.mpr ⟨z,hz,(checkSpec _ _ _ _ _).mpr a⟩⟩
      · rintro ⟨k,hk,t⟩
        obtain ⟨z,hz,a⟩ := List.any_eq_true.mp t
        obtain ⟨w,hw,hu⟩ := (validPanel n s es k []).mpr
          ⟨z,hz,⟨z,rfl⟩,(checkSpec _ _ _ _ _).mp a⟩
        exact ⟨(k,w),⟨Nat.le_of_lt_succ (List.mem_range.mp hk),hw⟩,hu⟩
    | prefixQ k p =>
      rw [question,compiled,validPanel,finiteTruth,extSpec]
      constructor
      · rintro ⟨z,hz,⟨u,e⟩,ok⟩
        subst z
        exact ⟨u,(wordMem _ _).mp hz,(checkSpec _ _ _ _ _).mpr ok⟩
      · rintro ⟨u,l,ok⟩
        exact ⟨_,(wordMem _ _).mpr l,⟨u,rfl⟩,(checkSpec _ _ _ _ _).mp ok⟩
  | finish h x p =>
    rw [question,compiled,finiteTruth,extSpec]
    simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
    constructor
    · rintro ⟨c,hc,t⟩
      have v := t 0 (Nat.pow_pos (by decide : 0 < 2))
      obtain ⟨u,e⟩ := List.isPrefixOf_iff_prefix.mp v.1.1
      subst c
      exact ⟨u,(rawOK _ _).mp hc,v.1.2,fun i hi => (t i hi).2⟩
    · rintro ⟨u,l,hc,ok⟩
      exact ⟨_,(rawOK _ _).mpr l,fun i hi =>
        ⟨⟨List.isPrefixOf_iff_prefix.mpr ⟨u,rfl⟩,hc⟩,ok i hi⟩⟩

-- A single language of binary strings. No closure from the caller is serialized.
def fixed (z : Bits) : Block :=
  let (n,s,q) := unpackQ z
  question n s q

def accepts (z : Bits) := answerBlock (fixed z)

theorem twoBlocks (z : Bits) :
    accepts z = true ↔ ∃ y : Bits, y.length = (fixed z).yes ∧
      ∀ u : Bits, u.length = (fixed z).no → (fixed z).test y u = true := by
  simp only [accepts,answerBlock,List.any_eq_true,List.all_eq_true,wordMem]

def yMax (n s : Nat) :=
  size n s + (dim n s+3) + K n*size n s + count n s*((dim n s+2)*dim n s)
def uMax (n s : Nat) := 1+n+dim n s+count n s*dim n s
def fits (n s : Nat) (z : Bits) :=
  z.length ≤ boundQ n s ∧ (fixed z).yes ≤ yMax n s ∧ (fixed z).no ≤ uMax n s

theorem shape (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    (question n s q).yes ≤ yMax n s ∧ (question n s q).no ≤ uMax n s := by
  have y (k : Nat) (hk : k ≤ dim n s+2) :
      (mats n s k).cap ≤ count n s*((dim n s+2)*dim n s) := by
    simp only [mats,vec,raw,bit,Nat.mul_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
  cases q with
  | live =>
    change (raw _).cap ≤ _ ∧ bit.cap ≤ _
    simp only [raw,vec,bit,Nat.mul_one,yMax,uMax]
    omega
  | build es v =>
    cases v with
    | below j =>
      have hj : j ≤ dim n s+1 := h.2
      have le := y j (by omega)
      simp only [question,compile,rangeWitness,dep,small,both,panel,counter,vec,raw,
        bit,Nat.mul_one,address,yMax,uMax]
      omega
    | prefixQ k p =>
      have le := y k h.2.1
      simp only [question,compile,both,panel,counter,vec,raw,bit,Nat.mul_one,address,yMax,uMax]
      omega
  | finish =>
    simp only [question,compile,raw,vec,bit,Nat.mul_one,address,yMax,uMax]
    omega

theorem interface (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    accepts (encode n s q) = finiteTruth n s q ∧ fits n s (encode n s q) := by
  obtain ⟨e,l⟩ := encoding _ _ _ h
  simp only [accepts,fits,fixed,e]
  exact ⟨blocksCorrect _ _ _,l,shape _ _ _ h⟩

variable {A : Type}

def emit (n s : Nat) : Program Query A → Program Bits A
  | .done a => .done a
  | .ask q f => .ask (encode n s q) (fun b => emit n s (f b))

def written : Program Bits A → Nat
  | .done _ => 0
  | .ask z f => z.length + written (f (accepts z))

theorem simulation (n s : Nat) (p : Program Query A)
    (h : safe (finiteTruth n s) (compact n s (3*size n s)) p) :
    runQ accepts (emit n s p) = runQ (finiteTruth n s) p ∧
    calls accepts (emit n s p) = calls (finiteTruth n s) p ∧
    safe accepts (fits n s) (emit n s p) ∧
    written (emit n s p) ≤ calls (finiteTruth n s) p * boundQ n s := by
  induction p with
  | done => exact ⟨rfl,rfl,trivial,by simp [emit,written,calls]⟩
  | ask q f ih =>
    obtain ⟨eq,b⟩ := interface _ _ _ h.1
    obtain ⟨r,c,t,w⟩ := ih _ h.2
    simp only [emit,runQ,calls,safe,written,eq,r,c,Nat.succ_mul]
    have l := b.1
    exact ⟨trivial,trivial,⟨b,t⟩,by omega⟩

def wire (n s : Nat) (bs : Bits) := emit n s (online n s bs)
def limitCalls (n s : Nat) := 2094*n*(size n s)^2

theorem bitSearch (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits)
    (len : bs.length = 2^n) :
    safe accepts (fits n s) (wire n s bs) ∧
    calls accepts (wire n s bs) ≤ limitCalls n s ∧
    written (wire n s bs) ≤ limitCalls n s * boundQ n s ∧
    result (solves n s bs) (runQ accepts (wire n s bs)) := by
  obtain ⟨t,c,_⟩ := Streaming.main n s hn hs bs len
  obtain ⟨r,a,f,w⟩ := simulation _ _ _ t
  unfold wire
  rw [a,r]
  refine ⟨f,c,Nat.le_trans w (Nat.mul_le_mul_right _ c),?_⟩
  rw [onlineEq]
  exact (verifiedQueries _ _ _ len).2

#print axioms bitSearch
end MCSP.Binary
