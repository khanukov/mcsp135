import MCSP.Snapshot
namespace MCSP.Snapshot
open Logic Binary
def cost (x : Words) := (x.flatMap unary).length
@[simp] theorem zeroW : cost [] = 0 := rfl
@[simp] theorem consW (i : Nat) (x : Words) : cost (i::x) = i+1+cost x := by
  simp [cost,unary,Nat.add_assoc]; omega
@[simp] theorem catW (x y : Words) : cost (x ++ y) = cost x + cost y := by simp [cost]
theorem opCost (o : Op) : opN o ≤ 3 := by cases o <;> decide
theorem boolCost (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem exprCost (k : Nat) (x : F) :
    largest x ≤ k → 2+cost (expr x) ≤ (k+16)*mass x := by
  induction x using F.rec (motive_2 := fun xs =>
      high largest xs ≤ k → cost (exprs xs) ≤ (k+16)*volume xs + 1) with
  | pin p =>
    cases p with
    | c b => have := boolCost b; simp only [expr,pinW,consW,zeroW,mass,Nat.mul_one]; omega
    | y | u => simp only [largest,pinHigh,expr,pinW,consW,zeroW,mass,Nat.mul_one]; omega
  | reg i => simp only [largest,expr,consW,zeroW,mass,Nat.mul_one]; omega
  | gate o f g hf hg =>
    intro h
    rw [largest,Nat.max_le] at h
    specialize hf h.1; specialize hg h.2
    have := opCost o
    simp only [expr,consW,catW,mass,Nat.mul_add,Nat.mul_one]; omega
  | bank xs f hs hf =>
    intro h
    rw [bankLargest,Nat.max_le] at h
    specialize hs h.1; specialize hf h.2
    simp only [expr,consW,catW,bankMass,Nat.mul_add,Nat.mul_one]; omega
  | nil => exact Nat.le_refl 1
  | cons x xs hx hs =>
    rename_i h
    rw [high,Nat.max_le] at h
    specialize hx h.1; specialize hs h.2
    have e : volume (x::xs) = mass x + volume xs := by simp [volume]
    simp only [exprs,consW,catW,e,Nat.mul_add]; omega

theorem exprsCost (k : Nat) (xs : List F) (h : high largest xs ≤ k) :
    cost (exprs xs) ≤ (k+16)*volume xs+1 := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    rw [high,Nat.max_le] at h
    specialize ih h.2
    have := exprCost k x h.1
    have e : volume (x::xs) = mass x + volume xs := by simp [volume]
    simp only [exprs,consW,catW,e,Nat.mul_add]; omega

theorem seqCost {α : Type} (k : Nat) (p : α → Words) (height width : α → Nat)
    (h : ∀ x, height x ≤ k → 2+cost (p x) ≤ (k+16)*width x)
    (xs : List α) (a : high height xs ≤ k) :
    cost (seqW p xs) ≤ (k+16)*total xs width + 1 := by
  induction xs with
  | nil => simp [seqW,total]
  | cons x xs ih =>
    rw [high,Nat.max_le] at a
    specialize ih a.2
    specialize h x a.1
    rw [seqW,consW,catW,total_cons,Nat.mul_add]; omega

theorem numCost (k : Nat) (xs : Words) (h : Emit.idsHigh xs ≤ k) :
    cost (nums xs) ≤ (k+16)*xs.length+1 := by
  have := seqCost k (fun i => [i]) id (fun _ => 1)
    (by intro x u; simp only [id_eq,consW,zeroW,Nat.mul_one] at *; omega) xs h
  rw [totalOne] at this
  exact this

theorem netCost (k : Nat) (gs : Net) (h : high gateHigh gs ≤ k) :
    cost (netW gs) ≤ (k+16)*(3*gs.length)+1 := by
  induction gs with
  | nil => simp [netW,seqW]
  | cons g gs ih =>
    rw [high,Nat.max_le] at h
    specialize ih h.2
    have l := h.1
    rw [gateHigh] at l
    have := opCost g.op
    unfold netW at *
    rw [seqW,consW,catW,List.length_cons,Nat.mul_succ,Nat.mul_add]
    simp only [gateW,consW,zeroW]; omega

theorem bitsCost (xs : Bits) : cost (bitsW xs) ≤ 4*xs.length+1 := by
  unfold bitsW
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons x xs ih =>
    have := boolCost x
    rw [seqW,consW,catW,List.length_cons]
    simp only [consW,zeroW]; omega
end MCSP.Snapshot

namespace MCSP.Snapshot
open Logic Binary
theorem emitCost (k : Nat) (st : Emit.State) (h : Emit.top st ≤ k) :
    cost (seqW taskW st.todo) + cost (nums st.ids) + cost (rowsW st.regs) +
      cost (netW st.rev) + st.next + 1 ≤ (k+16)*Emit.space st := by
  simp only [Emit.top,Nat.max_le] at h
  have t := seqCost k taskW Emit.taskHigh Emit.frame (by
    intro x v
    cases x with
    | visit f r =>
      rw [Emit.taskHigh,Nat.max_le] at v
      have := exprCost k f v.1
      have := numCost k r v.2
      have := Nat.mul_le_mul_left (k+16) (show mass f ≤ 2*mass f by omega)
      rw [taskW,consW,catW,Emit.frame,Nat.mul_add,Nat.mul_add]; omega
    | layer xs r =>
      rw [Emit.taskHigh,Nat.max_le] at v
      have := exprsCost k xs v.1
      have := numCost k r v.2
      have := Nat.mul_le_mul_left (k+16) (show volume xs ≤ 2*volume xs by omega)
      rw [taskW,consW,catW,Emit.frame,Nat.mul_add,Nat.mul_add]; omega
    | use f =>
      have := exprCost k f v
      have := Nat.mul_le_mul_left (k+16) (show mass f ≤ 2*mass f by omega)
      rw [taskW,consW,Emit.frame,Nat.mul_add]; omega
    | scan r i =>
      rw [Emit.taskHigh,Nat.max_le] at v
      have := numCost k r v.2
      rw [taskW,consW,consW,Emit.frame,Nat.mul_add]; omega
    | push o => have := opCost o; simp only [taskW,consW,zeroW,Emit.frame]; omega
    | cons => simp only [taskW,consW,zeroW,Emit.frame,Nat.mul_one]; omega) st.todo h.1
  have r := seqCost k nums Emit.idsHigh (fun r => r.length+1) (by
    intro x v
    have := numCost k x v
    rw [Nat.mul_succ]; omega) st.regs h.2.2.1
  have := numCost k st.ids h.2.1
  have := netCost k st.rev h.2.2.2.1
  simp only [Emit.space,Emit.rows,rowsW,Nat.mul_add,Nat.mul_one]
  omega

theorem printerCost (k : Nat) (st : Print.State) (h : high Print.partHigh st.jobs ≤ k) :
    cost (seqW jobW st.jobs) ≤ (k+16)*total st.jobs Print.used + 1 := by
  apply seqCost _ _ _ _ _ _ h
  intro x v
  cases x with
  | gates gs =>
    have := netCost k gs v
    rw [jobW,consW,Print.used,Nat.mul_succ]; omega
  | op o => have := opCost o; simp only [jobW,consW,zeroW,Print.used]; omega
  | num | ones => simp only [jobW,consW,zeroW,Print.used,Print.partHigh] at *; omega

theorem modeCost (st : Tape.Mode) : cost (modeW st) ≤ 16 := by
  cases st with
  | seek p => cases p with
    | first o => have := opCost o; simp only [modeW,targetW,consW,zeroW]; omega
    | second o b => have := opCost o; have := boolCost b; simp only [modeW,targetW,consW,zeroW]; omega
    | result => decide
  | home r => cases r with
    | next => decide
    | operand o b => have := opCost o; have := boolCost b; simp only [modeW,returnW,consW,zeroW]; omega
    | append b => cases b <;> decide
  | start | tag1 => decide
  | tag2 b | sweep b | halt b => cases b <;> decide
end MCSP.Snapshot

namespace MCSP.Snapshot
open Logic Binary

theorem stretch (k : Nat) (bs : Bits) : cost (bitsW bs) ≤ (k+16)*bs.length+1 := by
  have := Nat.mul_le_mul_right bs.length (show 4 ≤ k+16 by omega)
  have := bitsCost bs
  omega

theorem compactDump (x : Timed.Machine) : (dump x).length ≤ bitBudget x := by
  change cost (record x) ≤ _
  generalize h : largestScalar x = k
  unfold bitBudget
  rw [h,Nat.mul_comm,Nat.mul_succ]
  have b : (k+16)*footprint x ≤ (k+32)*footprint x :=
    Nat.mul_le_mul_right _ (by omega)
  refine Nat.le_trans ?_ (Nat.add_le_add_right b (k+32))
  cases x with
  | work z bs st =>
    have := stretch k z
    have := stretch k st.prog
    have := stretch k st.left
    have := stretch k st.right
    have := modeCost st.mode
    simp only [record,consW,zeroW,catW,footprint,Tape.cells,Nat.mul_add]
    omega
  | main x =>
    rw [record,consW]
    cases x with
    | ready z bs =>
      have := stretch k z
      simp only [mainW,consW,zeroW,catW,footprint]; omega
    | build z bs m u st =>
      rw [largestScalar] at h
      have := emitCost k st (by omega)
      have := stretch k z
      simp only [mainW,consW,zeroW,catW,footprint,Nat.mul_add]; omega
    | print z bs st =>
      have := printerCost k st (Nat.le_of_eq h)
      have := stretch k z
      have := stretch k st.data
      simp only [mainW,consW,zeroW,catW,footprint,Nat.mul_add]; omega
    | write z bs w u =>
      have := stretch k z
      have := stretch k w
      have := stretch k u
      simp only [mainW,consW,zeroW,catW,footprint,Nat.mul_add]; omega
    | clear z bs w v =>
      have := stretch k z
      have := stretch k w
      have := boolCost v
      simp only [mainW,consW,zeroW,catW,footprint,Nat.mul_add,Nat.mul_one]; omega
end MCSP.Snapshot

namespace MCSP
open Snapshot

-- A single polynomial covers the execution time multiplier and a lossless
-- binary representation of every intermediate state except the unread stream.
theorem binarySearchMachine :
    (∀ x y, dump x = dump y → stream x = stream y → x = y) ∧
    ∃ d : Nat, ∀ n s : Nat, 0 < n → n ≤ s →
      (∀ x, Timed.safeAt n s x → (dump x).length ≤ (n+s+2)^d) ∧
      resources n s ≤ (n+s+2)^d ∧ ∀ bs : Bits, bs.length = 2^n → provedSearch n s bs := by
  obtain ⟨d,h⟩ := bitSearchBound
  refine ⟨lossless,d,fun n s hn hs => ?_⟩
  obtain ⟨u,v⟩ := h n s hn hs
  exact ⟨fun x f => Nat.le_trans (compactDump x) (u x f).2,v⟩

#print axioms binarySearchMachine
end MCSP
