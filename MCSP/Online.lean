import MCSP.Bounds
namespace MCSP.Streaming
open Program

-- Only the 'step' interface receives the current symbol.
inductive State where
  | dead
  | live (i : Nat) (h : History) (x : Bits)

def beginPhase (n s i : Nat) (h : History) : Program Query State :=
  .ask (.live (errors h)) fun b => if b then
    chain (buildQ n s (errors h)) (fun x => .done (.live i h x))
    else .done .dead

def step (n s : Nat) : State → Bool → Program Query State
  | .dead, _ => .done .dead
  | .live i h x, b =>
    if predAt n s x i = b then .done (.live (i+1) h x)
    else beginPhase n s (i+1) ((i,b,x)::h)

def close (n s : Nat) : State → Program Query (Option Bits)
  | .dead => .done none
  | .live _ h x => finish n s h x

def drive (n s : Nat) (st : State) : Bits → Program Query (Option Bits)
  | [] => close n s st
  | b::bs => chain (step n s st b) (fun t => drive n s t bs)

def online (n s : Nat) (bs : Bits) :=
  chain (beginPhase n s 0 []) (fun t => drive n s t bs)

theorem assoc {A B C : Type} (p : Program Query A) (f : A → Program Query B)
    (g : B → Program Query C) :
    chain (chain p f) g = chain p (fun a => chain (f a) g) := by
  induction p with
  | done => rfl
  | ask q k ih =>
    simp only [chain]
    exact congrArg (Program.ask q) (funext ih)

theorem deadDrive (n s : Nat) (bs : Bits) :
    drive n s .dead bs = .done none := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem startEq (n s i : Nat) (h : History) (bs : Bits) :
    chain (beginPhase n s i h) (fun t => drive n s t bs) =
    restart n s h (fun x => drive n s (.live i h x) bs) := by
  unfold beginPhase restart
  rw [chain]
  congr 1
  funext b
  cases b
  · exact deadDrive _ _ _
  · simp only [if_true,assoc,chain]

theorem driveEq (n s : Nat) (bs : Bits) (i : Nat) (h : History) (x : Bits) :
    drive n s (.live i h x) bs = stream n s i h x bs := by
  induction bs generalizing i h x with
  | nil => rfl
  | cons b bs ih =>
    rw [drive,step,stream]
    split
    · exact ih _ _ _
    · rw [startEq]
      simp only [ih]

theorem onlineEq (n s : Nat) (bs : Bits) : online n s bs = algorithm n s bs := by
  rw [online,startEq,algorithm]
  simp only [driveEq]

-- Keep the input position externally so even a rejected stream is length checked.
inductive Output where
  | malformed
  | complete (code : Option Bits)


def consume (n s : Nat) (st : State) (seen : Nat) : Bits → Output
  | [] => if seen = 2^n then .complete (runQ (finiteTruth n s) (close n s st))
          else .malformed
  | b::bs => if seen < 2^n then
      consume n s (runQ (finiteTruth n s) (step n s st b)) (seen+1) bs
    else .malformed

theorem consumeEq (n s : Nat) (bs : Bits) (st : State) (seen : Nat) :
    consume n s st seen bs =
      if seen+bs.length = 2^n then .complete (runQ (finiteTruth n s) (drive n s st bs))
      else .malformed := by
  induction bs generalizing seen st with
  | nil => simp [consume,drive]
  | cons b bs ih =>
    rw [consume,List.length_cons,drive,chainRun]
    split
    · rw [ih,show seen+1+bs.length = seen+(bs.length+1) by omega]
    · rw [if_neg (by omega)]

def checked (n s : Nat) (bs : Bits) :=
  consume n s (runQ (finiteTruth n s) (beginPhase n s 0 [])) 0 bs

theorem checkedSpec (n s : Nat) (bs : Bits) :
    match checked n s bs with
    | .malformed => bs.length ≠ 2^n
    | .complete c => bs.length = 2^n ∧ result (solves n s bs) c := by
  rw [checked,consumeEq,Nat.zero_add]
  by_cases h : bs.length = 2^n
  · rw [if_pos h]
    have e := (verifiedQueries n s bs h).2
    rw [← onlineEq,online,chainRun] at e
    exact ⟨h,e⟩
  · rw [if_neg h]
    exact h
theorem main (n s : Nat) (p : 0 < n) (le : n ≤ s) (bs : Bits) (length : bs.length = 2^n) :
    safe (finiteTruth n s) (compact n s (3*size n s)) (online n s bs) ∧
    calls (finiteTruth n s) (online n s bs) ≤ 2094*n*(size n s)^2 ∧
    (match runQ (finiteTruth n s) (online n s bs) with
    | some c => valid n s c = true ∧ ∀ i (hi : i < bs.length), parse n s c i = some bs[i]
    | none => ∀ c, ¬ (valid n s c = true ∧ ∀ i (hi : i < bs.length), parse n s c i = some bs[i])) := by
  rw [onlineEq]
  obtain ⟨cost,ok⟩ := boundedMCSP n s p le bs length
  refine ⟨compactQueries _ _ _ length,cost,?_⟩
  cases h : runQ (finiteTruth n s) (algorithm n s bs) <;> rw [h] at ok <;> exact ok

#print axioms main
#print axioms checkedSpec
end MCSP.Streaming
