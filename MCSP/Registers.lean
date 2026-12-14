import MCSP.Blocks
namespace MCSP.Binary
open Streaming Program

def reg (n s : Nat) := both (address (n+1)) (both (pastFmt n s) (panel n s))
def storage (n s : Nat) := (reg n s).cap+1

def save (n s : Nat) : State → Bits
  | .dead => []
  | .live i h x => true :: (reg n s).put (i,h,x)

def restore (n s : Nat) : Bits → State
  | [] => .dead
  | _::bs => let (i,h,x) := ((reg n s).get bs).1; .live i h x

def healthy (n s : Nat) : State → Prop
  | .dead => True
  | .live i h x =>
    i ≤ 2^n ∧ validHistory n s (3*size n s) h ∧ x.length = K n*size n s

theorem regSpec (n s : Nat) (st : State) (ok : healthy n s st) :
    restore n s (save n s st) = st ∧ (save n s st).length ≤ storage n s := by
  cases st with
  | dead => exact ⟨rfl,Nat.zero_le _⟩
  | live i h x =>
    have l : i ≤ 2^n := ok.1
    have a : (reg n s).ok (i,h,x) := by
      have p : 0 < 2^n := Nat.pow_pos (by decide)
      refine ⟨?_,stored n s h ok.2.1,(rawOK _ _).mpr ok.2.2⟩
      change i < 2^(n+1)
      rw [Nat.pow_succ]; omega
    exact ⟨by simp only [restore,save,getPut _ _ a],Nat.succ_le_succ ((reg n s).short _ a)⟩

def approved (n s : Nat) {A : Type} :=
  @safe Query A (finiteTruth n s) (compact n s (3*size n s))

theorem splitSafe {A B : Type} (n s : Nat) (p : Program Query A) (f : A → Program Query B)
    (h : approved n s (chain p f)) :
    approved n s p ∧ approved n s (f (runQ (finiteTruth n s) p)) := by
  induction p with
  | done => exact ⟨trivial,h⟩
  | ask q g ih =>
    obtain ⟨a,b⟩ := ih _ h.2
    exact ⟨⟨h.1,a⟩,b⟩

theorem startInfo (n s i : Nat) (hs : History) (le : i ≤ 2^n)
    (fields : ∀ t ∈ hs, t.2.2.length = K n*size n s)
    (ok : approved n s (beginPhase n s i hs)) :
    healthy n s (runQ (finiteTruth n s) (beginPhase n s i hs)) ∧
    calls (finiteTruth n s) (beginPhase n s i hs) ≤ price n s := by
  have vh : validHistory n s (3*size n s) hs := ⟨ok.1,fields⟩
  rw [finiteCorrect]
  simp only [beginPhase,runQ,calls]
  split
  · rename_i alive
    have p : 0 < (space n s (errors hs)).length := (truthIff _ _ _).mp alive
    obtain ⟨_,l⟩ := safeBuild n s _ _ vh.1 p
    rw [chainRun,chainCalls,runQ,calls,(phase _ _ _ p).1]
    exact ⟨⟨le,vh,l⟩,by unfold price; omega⟩
  · exact ⟨trivial,by simp [calls,price]⟩

def atPosition (k : Nat) : State → Prop
  | .dead => True
  | .live i _ _ => i = k

theorem startAt (n s i : Nat) (h : History) :
    atPosition i (runQ (finiteTruth n s) (beginPhase n s i h)) := by
  simp only [beginPhase,runQ]
  split
  · rw [chainRun]; rfl
  · trivial

theorem stepInfo (n s k : Nat) (st : State) (b : Bool) (lt : k < 2^n)
    (pos : atPosition k st) (prev : healthy n s st)
    (ok : approved n s (step n s st b)) :
    healthy n s (runQ (finiteTruth n s) (step n s st b)) ∧
    atPosition (k+1) (runQ (finiteTruth n s) (step n s st b)) ∧
    calls (finiteTruth n s) (step n s st b) ≤ price n s := by
  cases st with
  | dead => exact ⟨trivial,trivial,Nat.zero_le _⟩
  | live i h x =>
    change i = k at pos
    subst i
    rw [step] at ok ⊢
    split
    · exact ⟨⟨lt,prev.2⟩,rfl,Nat.zero_le _⟩
    · rename_i e
      rw [if_neg e] at ok
      have fields : ∀ t ∈ ((k,b,x)::h), t.2.2.length = K n*size n s := by
        intro t ht
        rcases List.mem_cons.mp ht with a|a
        · subst t; exact prev.2.2
        · exact prev.2.1.2 t a
      obtain ⟨a,c⟩ := startInfo n s _ _ lt fields ok
      exact ⟨a,startAt _ _ _ _,c⟩

theorem closeCalls (n s : Nat) (st : State) :
    calls (finiteTruth n s) (close n s st) ≤ size n s+1 := by
  rw [finiteCorrect]
  cases st with
  | dead => exact Nat.zero_le _
  | live i h x => exact (finishSpec n s h x).1

-- The externally persistent value is a bit string. Program values exist only
-- within a turn and are interpreted through one-bit replies.
def boot (n s : Nat) : Program Bits Bits :=
  chain (emit n s (beginPhase n s 0 [])) fun st => .done (save n s st)

def advance (n s : Nat) (r : Bits) (b : Bool) : Program Bits Bits :=
  chain (emit n s (step n s (restore n s r) b)) fun st => .done (save n s st)

def finalize (n s : Nat) (r : Bits) := emit n s (close n s (restore n s r))

def execute (n s : Nat) (r : Bits) : Bits → Program Bits (Option Bits)
  | [] => finalize n s r
  | b::bs => chain (advance n s r b) fun u => execute n s u bs

def machine (n s : Nat) (bs : Bits) :=
  chain (boot n s) fun r => execute n s r bs

def turn {A : Type} (n s c : Nat) (p : Program Bits A) :=
  safe accepts (fits n s) p ∧ calls accepts p ≤ c

def invariant (n s : Nat) (r : Bits) : Bits → Prop
  | [] => r.length ≤ storage n s ∧ turn n s (size n s+1) (finalize n s r)
  | b::bs => r.length ≤ storage n s ∧ turn n s (price n s) (advance n s r b) ∧
      invariant n s (runQ accepts (advance n s r b)) bs

theorem packedTurn (n s : Nat) (p : Program Query State) (ok : approved n s p)
    (cost : calls (finiteTruth n s) p ≤ price n s) :
    turn n s (price n s) (chain (emit n s p) fun st => .done (save n s st)) ∧
    runQ accepts (chain (emit n s p) fun st => .done (save n s st)) =
      save n s (runQ (finiteTruth n s) p) ∧
    calls accepts (chain (emit n s p) fun st => .done (save n s st)) =
      calls (finiteTruth n s) p := by
  obtain ⟨e,c,t,_⟩ := simulation n s p ok
  unfold turn
  simp only [chainCalls,chainRun,e,c,runQ,calls,Nat.add_zero]
  exact ⟨⟨safeChain _ _ _ _ t trivial,cost⟩,trivial,trivial⟩

theorem loopSpec (n s : Nat) (bs : Bits) (st : State) (i : Nat)
    (len : i + bs.length = 2^n) (atI : atPosition i st) (validSt : healthy n s st)
    (ok : approved n s (drive n s st bs)) :
    invariant n s (save n s st) bs ∧
    runQ accepts (execute n s (save n s st) bs) = runQ (finiteTruth n s) (drive n s st bs) ∧
    calls accepts (execute n s (save n s st) bs) = calls (finiteTruth n s) (drive n s st bs) := by
  induction bs generalizing st i with
  | nil =>
    obtain ⟨e,l⟩ := regSpec n s st validSt
    rw [drive] at ok ⊢
    obtain ⟨r,c,t,_⟩ := simulation n s _ ok
    rw [execute,invariant,finalize,e]
    exact ⟨⟨l,t,by rw [c]; exact closeCalls _ _ _⟩,r,c⟩
  | cons b bs ih =>
    rw [List.length_cons] at len
    rw [drive] at ok ⊢
    obtain ⟨a,d⟩ := splitSafe n s _ _ ok
    obtain ⟨v,p,c⟩ := stepInfo n s i st b (by omega) atI validSt a
    obtain ⟨t,r,k⟩ := packedTurn n s _ a c
    obtain ⟨e,l⟩ := regSpec n s st validSt
    obtain ⟨u,eq,co⟩ := ih _ _ (by omega) p v d
    rw [invariant,execute,advance,e]
    refine ⟨⟨l,t,by rw [r]; exact u⟩,?_,?_⟩
    · rw [chainRun,chainRun _ (step _ _ _ _),r,eq]
    · rw [chainCalls,chainCalls _ (step _ _ _ _),r,k,co]

theorem registers (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits) (len : bs.length = 2^n) :
    turn n s (price n s) (boot n s) ∧
    invariant n s (runQ accepts (boot n s)) bs ∧
    calls accepts (machine n s bs) ≤ limitCalls n s ∧
    result (solves n s bs) (runQ accepts (machine n s bs)) := by
  have ok : approved n s (online n s bs) := (Streaming.main n s hn hs bs len).1
  have spec := boundedMCSP n s hn hs bs len
  rw [← onlineEq,online] at spec
  rw [online] at ok
  obtain ⟨a,d⟩ := splitSafe n s _ _ ok
  obtain ⟨v,c⟩ := startInfo n s 0 [] (Nat.zero_le _) (by simp) a
  obtain ⟨t,r,k⟩ := packedTurn n s _ a c
  obtain ⟨u,eq,co⟩ := loopSpec n s bs _ 0 (by simpa) (startAt _ _ _ _) v d
  rw [chainRun,chainCalls] at spec
  rw [machine,chainRun,chainCalls,boot,r,k,eq,co]
  exact ⟨t,u,spec⟩
#print axioms registers
end MCSP.Binary
