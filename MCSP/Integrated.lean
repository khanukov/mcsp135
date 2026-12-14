import MCSP.Growth

namespace MCSP
open Streaming Binary Driver Growth

def within (n s : Nat) (z : Bits) :=
  z.length ≤ Driver.capacity n s ∧
  match instr n s (Driver.unpack n s z) with
  | .query q _ => fits n s (encode n s q)
  | _ => True

namespace Device
-- Input is read only in ready mode. The original state persists through
-- communication, so the response needs no saved continuation.
inductive State where
  | ready (z bs : Bits)
  | write (z bs stack todo : Bits)
  | clear (z bs stack : Bits) (reply : Bool)

def fit (n s : Nat) : State → Prop
  | .ready z _ => within n s z
  | .write z _ w u => z.length ≤ Driver.capacity n s ∧ fits n s (w.reverse ++ u)
  | .clear z _ w _ => z.length ≤ Driver.capacity n s ∧ w.length ≤ boundQ n s

def resume (n s : Nat) (z bs : Bits) (b : Bool) :=
  let v := next (fun _ => b) n s bs (instr n s (Driver.unpack n s z))
  State.ready (pack n s v.1) v.2

def tick (n s : Nat) : State → State
  | .ready z bs =>
    match instr n s (Driver.unpack n s z) with
    | .query q _ => .write z bs [] (encode n s q)
    | _ => resume n s z bs false
  | .write z bs w (b::u) => .write z bs (b::w) u
  | .write z bs w [] => .clear z bs w (Binary.accepts w.reverse)
  | .clear z bs (_::w) b => .clear z bs w b
  | .clear z bs [] b => resume n s z bs b

def charge : State → Nat
  | .write _ _ _ [] => 1
  | _ => 0

inductive Run (n s : Nat) : State → Nat → Nat → State → Prop where
  | zero {x} : fit n s x → Run n s x 0 0 x
  | step {x t a y} : fit n s x → Run n s (tick n s x) t a y →
      Run n s x (t+1) (charge x + a) y

variable {n s : Nat}

theorem chain {x y z t u a b} (h : Run n s x t a y) (g : Run n s y u b z) :
    Run n s x (t+u) (a+b) z := by
  induction h with
  | zero => simpa using g
  | step f _ ih => rw [Nat.succ_add,Nat.add_assoc]; exact .step f (ih g)

theorem erase (z bs w : Bits) (b : Bool) (l : z.length ≤ Driver.capacity n s)
    (h : w.length ≤ boundQ n s) (e : fit n s (resume n s z bs b)) :
    Run n s (.clear z bs w b) (w.length+1) 0 (resume n s z bs b) := by
  induction w with
  | nil => exact .step (x := .clear z bs [] b) (a := 0) ⟨l,h⟩ (.zero e)
  | cons a w ih =>
    rw [List.length_cons] at h
    exact .step (x := .clear z bs (a::w) b) (a := 0) ⟨l,h⟩ (ih (by omega))

theorem send (z bs w u : Bits) (l : z.length ≤ Driver.capacity n s)
    (h : fits n s (w.reverse ++ u))
    (e : fit n s (resume n s z bs (Binary.accepts (w.reverse ++ u)))) :
    Run n s (.write z bs w u) (w.length+2*u.length+2) 1
      (resume n s z bs (Binary.accepts (w.reverse ++ u))) := by
  induction u generalizing w with
  | nil =>
    have hl := h.1
    simp only [List.append_nil,List.length_reverse] at e hl ⊢
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact .step (x := .write z bs w []) (a := 0) ⟨l,h⟩ (erase _ _ _ _ l hl e)
  | cons b u ih =>
    have r := ih (b::w) (by simpa using h) (by simpa using e)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at r ⊢
    rw [show w.length+2*(u.length+1)+2 = w.length+1+2*u.length+2+1 by omega]
    exact .step (x := .write z bs w (b::u)) (a := 1) ⟨l,h⟩ r

def cost (n s : Nat) := 2*boundQ n s+2

theorem one (z bs : Bits) (h : within n s z)
    (e : within n s (stepBits Binary.accepts n s z bs).1) :
    let v := stepBits Binary.accepts n s z bs
    ∃ t ≤ 1 + cost n s * v.2.2, Run n s (.ready z bs) t v.2.2 (.ready v.1 v.2.1) := by
  have f : fit n s (.ready z bs) := h
  obtain ⟨l,h⟩ := h
  simp only [stepBits] at e ⊢
  cases eq : instr n s (Driver.unpack n s z) with
  | query q g =>
    rw [eq] at h e
    have a : fits n s (encode n s q) := h
    have r := send z bs [] (encode n s q) l (by simpa) (by
      simp only [List.reverse_nil,List.nil_append,resume,eq,fit,next]
      exact e)
    simp only [List.reverse_nil,List.nil_append,resume,eq,next] at r
    refine ⟨0+2*(encode n s q).length+2+1,?_,?_⟩
    · simp only [charged,cost,Nat.mul_one]; have := a.1; omega
    · refine Run.step (a := 1) f ?_
      simp only [tick,eq,next]
      exact r
  | stop c | jump c =>
    rw [eq] at e
    refine ⟨1,by simp [charged],?_⟩
    refine Run.step (a := 0) (t := 0) f ?_
    simp only [tick,eq,resume,next]
    exact .zero e
  | input eof g =>
    rw [eq] at e
    refine ⟨1,by simp [charged],?_⟩
    refine Run.step (a := 0) (t := 0) f ?_
    simp only [tick,eq,resume,next]
    exact .zero e

theorem iterate (t : Nat) (z bs : Bits) (a : Nat)
    (h : ∀ i, within n s (loop Binary.accepts n s z bs a i).1) :
    let v := loop Binary.accepts n s z bs a t
    ∃ j k, a+k = v.2.2 ∧ j ≤ t + cost n s * k ∧
      Run n s (.ready z bs) j k (.ready v.1 v.2.1) := by
  induction t generalizing z bs a with
  | zero => exact ⟨0,0,rfl,by simp,.zero (h 0)⟩
  | succ t ih =>
    let v := stepBits Binary.accepts n s z bs
    have good : ∀ i, within n s (loop Binary.accepts n s v.1 v.2.1 (a+v.2.2) i).1 :=
      fun i => h (i+1)
    obtain ⟨u,b,r⟩ := one z bs (h 0) (h 1)
    obtain ⟨j,k,eq,le,g⟩ := ih _ _ _ good
    refine ⟨u+j,v.2.2+k,?_,?_,chain r g⟩
    · rw [← Nat.add_assoc]; exact eq
    · rw [Nat.mul_add]; unfold v; omega

theorem complete (hn : 0 < n) (hs : n ≤ s) (bs : Bits) (len : bs.length = 2^n) :
    ∃ t a z c, t ≤ 5*2^n + 5*envelope n s ∧ a ≤ limitCalls n s ∧
      Run n s (.ready (startBits n s) bs) t a (.ready z []) ∧
      Driver.unpack n s z = .halt c ∧ result (solves n s bs) c := by
  obtain ⟨ok,b,l,c,f,e⟩ := machineSpec n s hn hs bs len
  have good : ∀ i, within n s (trace n s bs i).1 :=
    fun i => ⟨(ok i).1,(ok i).2.2⟩
  obtain ⟨t,a,eq,u,r⟩ := iterate (limit n s) _ _ _ good
  rw [Nat.zero_add] at eq
  have cap := Nat.le_trans (Nat.le_of_eq eq) b
  change Run _ _ _ _ _ (.ready _ (trace n s bs (limit n s)).2.1) at r
  rw [l] at r
  refine ⟨_,_,_,_,?_,cap,r,f,e⟩
  have w : cost n s * a ≤ ticksMax n s :=
    Nat.mul_le_mul (by unfold cost; omega) cap
  unfold limit at u
  unfold envelope
  omega
end Device
end MCSP
