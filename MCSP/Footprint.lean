import MCSP.Main

namespace MCSP.Logic.Emit

-- Count one slot per scalar, and charge for every occurrence of a subterm
-- or register list, even if two occurrences share a pointer.
def frame : Task → Nat
  | .visit f r => 2*mass f + r.length + 3
  | .layer xs r => 2*volume xs + r.length + 3
  | .use f => 2*mass f + 2
  | .scan r _ => r.length + 3
  | .push _ => 2
  | .cons => 1

def width : Task → Nat
  | .visit _ r | .layer _ r | .scan r _ => r.length
  | _ => 0

def maximum : List Task → Nat
  | [] => 0
  | t::ts => max (width t) (maximum ts)

def rows (rs : List (List Nat)) := total rs (fun r => r.length + 1)
def peak (s : State) := max (maximum s.todo) (rows s.regs)
def space (s : State) :=
  total s.todo frame + s.ids.length + rows s.regs + 3*s.rev.length + 1

theorem peakStep (m n : Nat) (s : State) : peak (step m n s) ≤ peak s + 1 := by
  unfold step
  split <;> simp only [peak,maximum,width,rows,total_cons,List.length_cons,List.length_nil] <;> omega

theorem frameStep (m n : Nat) (s : State) :
    space (step m n s) ≤ space s + peak s + 8 := by
  have a (t : F) (ts : List F) : volume (t::ts) = mass t + volume ts := by simp [volume]
  unfold step
  split <;> simp only [space,peak,maximum,frame,width,rows,total_cons,List.length_cons,
    List.length_nil,mass.eq_1,mass.eq_2,mass.eq_3,bankMass,a] <;> omega

theorem peakInit (m n : Nat) (f : F) (t : Nat) :
    peak (runFor m n (init m n f) t) ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [CircuitMachine.addClock]
    exact Nat.le_trans (peakStep _ _ _) (Nat.add_le_add_right ih _)

theorem bounded (m n : Nat) (f : F) (t k : Nat) (b : t ≤ k) :
    space (runFor m n (init m n f) t) ≤ 2*mass f + 4 + t*(k+8) := by
  induction t with
  | zero => simp [runFor,space,init,total,frame,rows]
  | succ t ih =>
    specialize ih (by omega)
    have p := peakInit m n f t
    have q := frameStep m n (runFor m n (init m n f) t)
    rw [CircuitMachine.addClock,Nat.succ_mul t]
    omega

end MCSP.Logic.Emit

namespace MCSP.Logic.Print
def used : Part → Nat
  | .gates gs => 3*gs.length+1
  | .op _ => 2
  | _ => 2

theorem stored (ps : List Part) (w : Bits) :
    total ps used ≤ 2*time ps ∧ w.length ≤ (finish ps w).length := by
  induction ps generalizing w with
  | nil => exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih (put w p)
    have q : used p ≤ 2*fee p := by cases p <;> simp [used,fee] <;> omega
    refine ⟨?_,Nat.le_trans ?_ b⟩
    · unfold time at *
      rw [total_cons,total_cons]; omega
    · cases p <;> simp [put]
end MCSP.Logic.Print

namespace MCSP
open Logic Growth Binary CircuitMachine

def footprint : Timed.Machine → Nat
  | .main (.ready z _) => z.length
  | .main (.build z _ _ _ st) => z.length + Emit.space st + 2
  | .main (.print z _ st) => z.length + total st.jobs Print.used + st.data.length
  | .main (.write z _ w u) => z.length + w.length + u.length
  | .main (.clear z _ w _) => z.length + w.length + 1
  | .work z _ st => z.length + Tape.cells st + st.prog.length

def spaceCap (n s : Nat) := 4*resources n s + 10 + emitCap n s*(emitCap n s+8)

theorem memoryBound (n s : Nat) (x : Timed.Machine) (h : Timed.safeAt n s x) :
    footprint x ≤ spaceCap n s := by
  unfold spaceCap resources envelope
  cases x with
  | work z bs st =>
    obtain ⟨a,b,c⟩ := h
    rw [footprint]; omega
  | main x =>
    change fit n s x at h
    cases x with
    | ready z bs =>
      have u := h.1
      rw [footprint]; omega
    | build z bs m u st =>
      obtain ⟨l,_,f,t,b,k,rfl⟩ := h
      have d := Emit.bounded m u (narrow m u (priceF (roof n s)) f) t _ k
      rw [narrowSize] at d
      have p := Nat.mul_le_mul_right (emitCap n s+8) k
      rw [footprint]; omega
    | print z bs st =>
      obtain ⟨l,k,b⟩ := h
      obtain ⟨p,q⟩ := Print.stored st.jobs st.data
      rw [footprint]; omega
    | write z bs w u =>
      obtain ⟨l,k⟩ := h
      rw [List.length_append,List.length_reverse] at k
      rw [footprint]; omega
    | clear z bs w a =>
      obtain ⟨l,k⟩ := h
      rw [footprint]; omega

theorem spacePoly : Poly spaceCap := by
  have e : Poly emitCap := Growth.mul (Growth.add pricePoly (Growth.const 6)) pricePoly
  exact Growth.add (Growth.add (Growth.mul (Growth.const 4) resourcesPoly) (Growth.const 10))
    (Growth.mul e (Growth.add e (Growth.const 8)))

theorem costedSearch :
    ∃ d : Nat, ∀ n s : Nat, 0 < n → n ≤ s →
      (∀ x, Timed.safeAt n s x → footprint x ≤ (n+s+2)^d) ∧
      resources n s ≤ (n+s+2)^d ∧ ∀ bs : Bits, bs.length = 2^n → provedSearch n s bs := by
  obtain ⟨d,h⟩ := Growth.add spacePoly resourcesPoly
  refine ⟨d,fun n s hn hs => ?_⟩
  have bound : spaceCap n s + resources n s ≤ (n+s+2)^d := h n s
  exact ⟨fun x u => Nat.le_trans (memoryBound n s x u) (by omega),by omega,searchCorrect n s hn hs⟩

#print axioms costedSearch
end MCSP
