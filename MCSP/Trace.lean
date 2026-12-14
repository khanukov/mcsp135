import MCSP.SnapshotBound
namespace MCSP.Timed
open Snapshot Logic Driver Binary

def load : Machine → Bits → Machine
  | .main (.ready z _), bs => .main (.ready z bs)
  | .main (.build z _ m u st), bs => .main (.build z bs m u st)
  | .main (.print z _ st), bs => .main (.print z bs st)
  | .main (.write z _ w v), bs => .main (.write z bs w v)
  | .main (.clear z _ w a), bs => .main (.clear z bs w a)
  | .work z _ st, bs => .work z bs st

def localStep (f : Bits → Machine) (b : Bool) (ys : Bits) :=
  f (b::ys) = load (f [b]) (stream (f [b]) ++ ys) ∧
    (stream (f [b]) = [b] ∨ stream (f [b]) = [])

theorem resumeLocal (n s : Nat) (z : Bits) (a b : Bool) (ys : Bits) :
    localStep (fun bs => .main (CircuitMachine.resume n s z bs a)) b ys := by
  unfold localStep CircuitMachine.resume
  cases instr n s (Driver.unpack n s z) <;> simp [next,stream,load]

theorem readyLocal (n s : Nat) (z : Bits) (b : Bool) (ys : Bits) :
    localStep (fun bs => .main (CircuitMachine.tick n s (.ready z bs))) b ys := by
  simp only [localStep,CircuitMachine.tick]
  cases instr n s (Driver.unpack n s z) <;>
    first | exact resumeLocal n s z false b ys | simp [CircuitMachine.beginQuery,stream,load]

-- Any nonempty suffix may be replaced by its first bit for one step.
-- Put the uninspected remainder back after the step, whether it read or paused.
theorem causal (n s : Nat) (x : Machine) (b : Bool) (ys : Bits) :
    localStep (fun bs => tick n s (load x bs)) b ys := by
  cases x with
  | work z bs st =>
    cases u : st.mode with
    | halt a =>
      simp only [load,tick,u]
      unfold localStep store
      cases Driver.unpack n s z with
      | wait q => cases q <;> simp [stream,load]
      | _ => simp [stream,load]
    | _ => simp [load,tick,u,localStep,stream]
  | main x =>
    cases x with
    | ready z bs =>
      cases u : Driver.unpack n s z with
      | wait q => cases q <;> simp [localStep,load,tick,u,CircuitMachine.tick,instr,
          CircuitMachine.resume,next,stream]
      | _ =>
        simp only [localStep,load,tick,u]
        exact readyLocal n s z b ys
    | clear z bs w a =>
      cases w with
      | nil => exact resumeLocal n s z a b ys
      | cons => simp [localStep,load,tick,CircuitMachine.tick,stream]
    | write z bs w v => cases v <;> simp [localStep,load,tick,CircuitMachine.tick,stream]
    | build z bs m u st =>
      by_cases t : st.todo.isEmpty = true <;>
        simp [localStep,load,tick,CircuitMachine.tick,t,stream]
    | print z bs st =>
      by_cases t : st.jobs.isEmpty = true <;>
        simp [localStep,load,tick,CircuitMachine.tick,t,stream]

def sent : Machine → Nat
  | .main (.write _ _ w []) => w.length
  | _ => 0

def traffic (n s : Nat) : Nat → Machine → Nat
  | 0, _ => 0
  | t+1, x => sent x + traffic n s t (tick n s x)

theorem sentBound (n s : Nat) (x : Machine) (h : safeAt n s x) :
    sent x ≤ calls x * queryCap n s := by
  cases x with
  | work => exact Nat.zero_le _
  | main x =>
    cases x with
    | write z bs w v =>
      cases v with
      | nil =>
        have l := h.2
        simpa [sent,calls,CircuitMachine.charge] using l
      | cons => exact Nat.zero_le _
    | _ => exact Nat.zero_le _

theorem trafficBound {n s t a : Nat} {x y : Machine} (h : Path n s x t a y) :
    traffic n s t x ≤ a * queryCap n s := by
  induction h with
  | idle => exact Nat.zero_le _
  | step f _ ih =>
    rw [traffic,Nat.add_mul]
    exact Nat.add_le_add (sentBound _ _ _ f) ih

theorem trafficCap {n s t a : Nat} {x y : Machine} (h : Path n s x t a y)
    (l : a ≤ 2094*n*(size n s)^2) : traffic n s t x ≤ resources n s := by
  have b := Nat.mul_le_mul_right (queryCap n s) (show a ≤ limitCalls n s from l)
  exact Nat.le_trans (trafficBound h) (by unfold resources; omega)
end MCSP.Timed
