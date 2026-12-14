import MCSP.Footprint

namespace MCSP.Logic
def high {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => max (f x) (high f xs)

def pinHigh : Pin → Nat
  | .c _ => 0
  | .y i | .u i => i

def largest : F → Nat
  | .pin p => pinHigh p
  | .reg i => i
  | .gate _ a b => max (largest a) (largest b)
  | .bank xs f => max ((xs.map (fun x => largest x)).foldr max 0) (largest f)

theorem bankLargest (xs : List F) (f : F) :
    largest (.bank xs f) = max (high largest xs) (largest f) := by
  rw [largest]
  congr 1
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.foldr_cons,high,ih]

theorem largestNarrow (m n d : Nat) (f : F) :
    largest (narrow m n d f) ≤ 2+m+n+d := by
  induction f using F.rec (motive_2 := fun xs =>
    high largest (xs.map (narrow m n d)) ≤ 2+m+n+d) with
  | pin p => cases p <;> simp only [narrow,clip,largest,pinHigh] <;> omega
  | reg i => rw [narrow,largest]; omega
  | gate o a b ha hb => rw [narrow,largest]; omega
  | bank xs f hx hf => rw [narrow,bankLargest]; omega
  | nil => exact Nat.zero_le _
  | cons x xs hx hs => rw [List.map_cons,high]; omega

def gateHigh (g : Gate) := max g.l g.r

namespace Emit
def idsHigh (xs : List Nat) := high id xs
def taskHigh : Task → Nat
  | .visit f r => max (largest f) (idsHigh r)
  | .layer xs r => max (high largest xs) (idsHigh r)
  | .use f => largest f
  | .scan r i => max i (idsHigh r)
  | .push _ | .cons => 0

def top (st : State) :=
  max (high taskHigh st.todo) (max (idsHigh st.ids)
    (max (high idsHigh st.regs) (max (high gateHigh st.rev) st.next)))

theorem pinBound (m n : Nat) (p : Pin) : pinId m n p ≤ 2+m+n := by
  cases p with
  | c b => cases b <;> simp [pinId] <;> omega
  | y | u => rw [pinId]; split <;> omega

theorem topStep (m n : Nat) (s : State) : top (step m n s) ≤ max (top s) (2+m+n) + 1 := by
  generalize h : max (top s) (2+m+n) = k
  have a : top s ≤ k := by rw [← h]; exact Nat.le_max_left _ _
  have b : 2+m+n ≤ k := by rw [← h]; exact Nat.le_max_right _ _
  clear h
  unfold step
  split
  case h_1 =>
    have t (p : Pin) := Nat.le_trans (pinBound m n p) b
    simp only [top,high,taskHigh,idsHigh,id_eq,largest.eq_1,Nat.max_le] at a ⊢
    refine ⟨?_,⟨⟨Nat.le.step (t _),?_⟩,?_⟩⟩ <;> omega
  all_goals
    simp only [top,high,taskHigh,idsHigh,id_eq,gateHigh,bankLargest,
      largest.eq_1,largest.eq_2,largest.eq_3,Nat.max_le] at a ⊢ <;> omega

theorem topBound (m n d : Nat) (f : F) (t : Nat) :
    top (runFor m n (init m n (narrow m n d f)) t) ≤ 2+m+n+d+t := by
  induction t with
  | zero =>
    have := largestNarrow m n d f
    simp only [runFor,init,top,high,idsHigh,taskHigh]; omega
  | succ t ih =>
    rw [CircuitMachine.addClock]
    have := topStep m n (runFor m n (init m n (narrow m n d f)) t)
    omega
end Emit
end MCSP.Logic

namespace MCSP.Logic.Print
open Binary
def partHigh : Part → Nat
  | .gates gs => high gateHigh gs
  | .op _ => 0
  | .num k | .ones k => k

theorem gateMax (gs : Net) : high gateHigh gs ≤ (sendNet gs.reverse).length := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    rw [high,List.reverse_cons,cat,List.length_append]
    simp only [sendNet,unary,List.length_append,List.length_replicate,gateHigh]
    omega

theorem jobMax (ps : List Part) : high partHigh ps ≤ time ps := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have b : partHigh p ≤ fee p := by
      cases p with
      | gates gs => have := gateMax gs; rw [partHigh,fee]; omega
      | num | ones | op => simp [partHigh,fee]
    unfold time at ih ⊢
    rw [high,total_cons]; omega
end MCSP.Logic.Print

namespace MCSP
open Logic Growth CircuitMachine

-- All other fields are finite control, single bits or list structure.
def largestScalar : Timed.Machine → Nat
  | .main (.build _ _ m u st) => max (max m u) (Emit.top st)
  | .main (.print _ _ st) => high Print.partHigh st.jobs
  | _ => 0

theorem scalarBound (n s : Nat) (x : Timed.Machine) (h : Timed.safeAt n s x) :
    largestScalar x ≤ resources n s := by
  cases x with
  | work => exact Nat.zero_le _
  | main x =>
    change fit n s x at h
    cases x with
    | ready | clear | write => exact Nat.zero_le _
    | build z bs m u st =>
      obtain ⟨_,a,f,t,_,k,rfl⟩ := h
      have := Emit.topBound m u (priceF (roof n s)) f t
      rw [largestScalar]
      unfold resources; omega
    | print z bs st =>
      have := Nat.le_trans (Print.jobMax st.jobs) h.2.1
      rw [largestScalar]
      unfold resources; omega

-- Fixed-width upper budget, allowing delimiters and finite tags on each slot.
-- Includes a separate allowance for a mode and the top-level list boundaries.
def bitBudget (x : Timed.Machine) :=
  (footprint x + 1) * (largestScalar x + 32)

def bitCap (n s : Nat) := (spaceCap n s + 1)*(resources n s+32)
theorem bitPoly : Poly bitCap :=
  Growth.mul (Growth.add spacePoly (Growth.const 1)) (Growth.add resourcesPoly (Growth.const 32))

theorem bitBound (n s : Nat) (x : Timed.Machine) (h : Timed.safeAt n s x) :
    bitBudget x ≤ bitCap n s :=
  Nat.mul_le_mul (Nat.add_le_add_right (memoryBound n s x h) _)
    (Nat.add_le_add_right (scalarBound n s x h) _)

theorem bitSearchBound :
    ∃ d : Nat, ∀ n s : Nat, 0 < n → n ≤ s →
      (∀ x, Timed.safeAt n s x →
        largestScalar x ≤ (n+s+2)^d ∧ bitBudget x ≤ (n+s+2)^d) ∧
      resources n s ≤ (n+s+2)^d ∧ ∀ bs : Bits, bs.length = 2^n → provedSearch n s bs := by
  obtain ⟨d,h⟩ := Growth.add bitPoly resourcesPoly
  refine ⟨d,fun n s hn hs => ?_⟩
  have cap : bitCap n s + resources n s ≤ (n+s+2)^d := h n s
  refine ⟨?_,by omega,searchCorrect n s hn hs⟩
  intro x f
  exact ⟨Nat.le_trans (scalarBound _ _ _ f) (by omega),
    Nat.le_trans (bitBound _ _ _ f) (by omega)⟩

#print axioms bitSearchBound
end MCSP
