import MCSP.Narrow

namespace MCSP
open Streaming Binary Driver Growth

open Logic
namespace CircuitMachine

def within (n s : Nat) (z : Bits) :=
  z.length ≤ Driver.capacity n s ∧
  match instr n s (Driver.unpack n s z) with
  | .query q _ => compact n s (3*size n s) q
  | _ => True

theorem withinConfig (n s : Nat) (bs z : Bits)
    (l : z.length ≤ Driver.capacity n s) (v : config n s bs (Driver.unpack n s z)) :
    within n s z := by
  refine ⟨l,?_⟩
  generalize Driver.unpack n s z = m at v ⊢
  cases m with
  | wait st => cases st <;> trivial
  | check i h => exact v.2.1
  | range i h a u r =>
    cases r with
    | zero => trivial
    | succ r =>
      have h1 := v.2.2.1
      have h2 := v.2.2.2.1
      exact ⟨v.2.1.1,show (a+u)/2 ≤ dim n s + 1 by omega⟩
  | panel i h k p r =>
    cases r with
    | zero => trivial
    | succ r =>
      have h1 := v.2.2.2
      exact ⟨v.2.1.1,v.2.2.1,by simp; omega⟩
  | test h x => exact ⟨v.2.1,v.2.2,Nat.zero_le _⟩
  | output h x p r =>
    cases r with
    | zero => trivial
    | succ r =>
      have h1 := v.2.2.2
      exact ⟨v.2.1,v.2.2.1,by simp; omega⟩
  | halt => trivial

def emitCap (n s : Nat) := (priceF (roof n s)+6)*priceF (roof n s)
def printCap (n s : Nat) := queryCap n s + 4*netCap n s+5
def cost (n s : Nat) := emitCap n s + printCap n s + 2*queryCap n s + 4
def overhead (n s : Nat) := (5+cost n s)*limitCalls n s

-- Input is read only in ready mode. The original state persists through
-- communication, so the response needs no saved continuation.
inductive State where
  | ready (z bs : Bits)
  | build (z bs : Bits) (m u : Nat) (st : Emit.State)
  | print (z bs : Bits) (st : Print.State)
  | write (z bs stack todo : Bits)
  | clear (z bs stack : Bits) (reply : Bool)

def fit (n s : Nat) : State → Prop
  | .ready z _ => within n s z
  | .build z _ m u a => z.length ≤ Driver.capacity n s ∧
      2+m+u ≤ netCap n s ∧ ∃ f t, mass f ≤ priceF (roof n s) ∧ t ≤ emitCap n s ∧
        a = Emit.runFor m u (Emit.init m u (narrow m u (priceF (roof n s)) f)) t
  | .print z _ a => z.length ≤ Driver.capacity n s ∧ Print.time a.jobs ≤ printCap n s ∧
      (Print.finish a.jobs a.data).length ≤ queryCap n s
  | .write z _ w u => z.length ≤ Driver.capacity n s ∧ (w.reverse ++ u).length ≤ queryCap n s
  | .clear z _ w _ => z.length ≤ Driver.capacity n s ∧ w.length ≤ queryCap n s

def resume (n s : Nat) (z bs : Bits) (b : Bool) :=
  let v := next (fun _ => b) n s bs (instr n s (Driver.unpack n s z))
  State.ready (pack n s v.1) v.2

def beginQuery (n s : Nat) (z bs : Bits) (q : Query) :=
  let t := question n s (normal q)
  State.build z bs t.yes t.no (Emit.init t.yes t.no (narrow t.yes t.no (priceF (roof n s)) (matrix n s q)))

def tick (n s : Nat) : State → State
  | .ready z bs =>
    match instr n s (Driver.unpack n s z) with
    | .query q _ => beginQuery n s z bs q
    | _ => resume n s z bs false
  | .build z bs m u st =>
    if st.todo.isEmpty then
      .print z bs (Print.init m u (st.ids.headD 0) (st.next-(2+m+u)) st.rev)
    else .build z bs m u (Emit.step m u st)
  | .print z bs st =>
    if st.jobs.isEmpty then .write z bs [] st.data
    else .print z bs (Print.step st)
  | .write z bs w (b::u) => .write z bs (b::w) u
  | .write z bs w [] => .clear z bs w (circuitTruth w.reverse)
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
    (h : w.length ≤ queryCap n s) (e : fit n s (resume n s z bs b)) :
    Run n s (.clear z bs w b) (w.length+1) 0 (resume n s z bs b) := by
  induction w with
  | nil => exact .step (x := .clear z bs [] b) (a := 0) ⟨l,h⟩ (.zero e)
  | cons a w ih =>
    rw [List.length_cons] at h
    exact .step (x := .clear z bs (a::w) b) (a := 0) ⟨l,h⟩ (ih (by omega))

theorem send (z bs w u : Bits) (l : z.length ≤ Driver.capacity n s)
    (h : (w.reverse ++ u).length ≤ queryCap n s)
    (e : fit n s (resume n s z bs (circuitTruth (w.reverse ++ u)))) :
    Run n s (.write z bs w u) (w.length+2*u.length+2) 1
      (resume n s z bs (circuitTruth (w.reverse ++ u))) := by
  induction u generalizing w with
  | nil =>
    have hl := h
    simp only [List.append_nil,List.length_reverse] at e hl ⊢
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact .step (x := .write z bs w []) (a := 0) ⟨l,h⟩ (erase _ _ _ _ l hl e)
  | cons b u ih =>
    have r := ih (b::w) (by simpa using h) (by simpa using e)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at r ⊢
    rw [show w.length+2*(u.length+1)+2 = w.length+1+2*u.length+2+1 by omega]
    exact .step (x := .write z bs w (b::u)) (a := 1) ⟨l,h⟩ r

-- Include exactly the steps up to the first empty job stack.
theorem printRun (z bs : Bits) (st : Print.State) (l : z.length ≤ Driver.capacity n s)
    (p : Print.time st.jobs ≤ printCap n s)
    (a : (Print.finish st.jobs st.data).length ≤ queryCap n s)
    (e : fit n s (resume n s z bs (circuitTruth (Print.finish st.jobs st.data)))) :
    ∃ t ≤ Print.time st.jobs + 2*queryCap n s + 3,
      Run n s (.print z bs st) t 1 (resume n s z bs (circuitTruth (Print.finish st.jobs st.data))) := by
  induction st using (measure (fun x : Print.State => Print.time x.jobs)).wf.induction with
  | h st ih =>
    have f : fit n s (.print z bs st) := ⟨l,p,a⟩
    rcases st with ⟨_|⟨x,xs⟩,w⟩
    · change w.length ≤ queryCap n s at a
      have r := send z bs [] w l (by simpa) (by simp; exact e)
      simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add] at r
      exact ⟨2*w.length+2+1,by omega,Run.step (a:=1) f r⟩
    · obtain ⟨le,eq⟩ := Print.progress x xs w
      change Print.time (x::xs) ≤ printCap n s at p
      obtain ⟨t,b,r⟩ := ih (Print.step ⟨x::xs,w⟩) le (Nat.le_trans (Nat.le_of_lt le) p)
        (by rw [eq]; exact a) (by rw [eq]; exact e)
      rw [eq] at r
      exact ⟨t+1,by dsimp only; omega,Run.step (a:=1) f r⟩

theorem addClock (m u : Nat) (x : Emit.State) (t : Nat) :
    Emit.runFor m u x (t+1) = Emit.step m u (Emit.runFor m u x t) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (Emit.step m u x)

theorem doneClock (m u : Nat) (x : Emit.State) (t : Nat) (e : x.todo = []) :
    Emit.runFor m u x t = x := by
  rcases x with ⟨a,i,r,g,b⟩
  change a = [] at e
  subst a
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem liftEmit (z bs : Bits) (m u : Nat) (f : F) (st : Emit.State) (i k : Nat)
    (l : z.length ≤ Driver.capacity n s) (w : 2+m+u ≤ netCap n s)
    (b : mass f ≤ priceF (roof n s))
    (eq : st = Emit.runFor m u (Emit.init m u (narrow m u (priceF (roof n s)) f)) i)
    (p : i+k ≤ emitCap n s) (out : State) (c : Nat)
    (endRun : ∃ t ≤ c, Run n s (.build z bs m u (Emit.runFor m u st k)) t 1 out) :
    ∃ t ≤ k+c, Run n s (.build z bs m u st) t 1 out := by
  induction k generalizing st i with
  | zero => simpa [Emit.runFor]
  | succ k ih =>
    by_cases e : st.todo = []
    · rw [doneClock _ _ _ _ e] at endRun
      obtain ⟨t,h,r⟩ := endRun
      exact ⟨t,by omega,r⟩
    · have h : fit n s (.build z bs m u st) := ⟨l,w,f,i,b,by omega,eq⟩
      obtain ⟨t,h1,r⟩ := ih (Emit.step m u st) (i+1) (by rw [eq,addClock]) (by omega) endRun
      refine ⟨t+1,by omega,Run.step (a:=1) h ?_⟩
      simpa [tick,e]

theorem compileRun (z bs : Bits) (q : Query) (l : z.length ≤ Driver.capacity n s)
    (a : compact n s (3*size n s) q)
    (e : fit n s (resume n s z bs (Binary.accepts (encode n s q)))) :
    ∃ t ≤ cost n s, Run n s (beginQuery n s z bs q) t 1
      (resume n s z bs (Binary.accepts (encode n s q))) := by
  let c := compiler n s q
  let m := (question n s (normal q)).yes
  let u := (question n s (normal q)).no
  let f := matrix n s q
  obtain ⟨_,h,g⟩ := compilerSize n s q a
  change 2+m+u+c.net.length ≤ netCap n s at h
  change (serialize c).length ≤ queryCap n s at g
  have w : 2+m+u ≤ netCap n s := by omega
  have b := matrixCost n s q a
  have p : Print.time (Print.start c).jobs ≤ printCap n s := by
    have := Print.timeInit c; unfold printCap; omega
  rw [← (requestSpec _ _ _ a).2] at e ⊢
  obtain ⟨t,ht,r⟩ := printRun z bs (Print.start c) l p
    (by rw [Print.finishInit]; exact g) (by rw [Print.finishInit]; exact e)
  rw [Print.finishInit] at r
  have aux := Emit.builds m u (priceF (roof n s)) (narrow m u (priceF (roof n s)) f)
    (by rw [narrowSize]; exact b)
  dsimp only at aux
  rw [narrowBuild _ _ _ _ b] at aux
  obtain ⟨k,hk,a1⟩ := aux
  change k ≤ emitCap n s at hk
  change Emit.runFor m u (Emit.init m u (narrow m u (priceF (roof n s)) f)) k =
    ⟨[],[c.out],[],c.net.reverse,2+m+u+c.net.length⟩ at a1
  have h0 : fit n s (.build z bs m u (Emit.runFor m u (Emit.init m u (narrow m u (priceF (roof n s)) f)) k)) :=
    ⟨l,w,f,k,b,hk,rfl⟩
  have final : Run n s (.build z bs m u (Emit.runFor m u (Emit.init m u (narrow m u (priceF (roof n s)) f)) k))
      (t+1) 1 (resume n s z bs (circuitTruth (serialize c))) := by
    refine Run.step (a:=1) h0 ?_
    rw [a1]
    simp only [tick,List.isEmpty_nil,if_true,List.headD_cons,Nat.add_sub_cancel_left]
    exact r
  obtain ⟨j,jh,u1⟩ := liftEmit z bs m u f (Emit.init m u (narrow m u (priceF (roof n s)) f)) 0 k l w b rfl
    (by omega) _ (t+1) ⟨_,Nat.le_refl _,final⟩
  exact ⟨j,by unfold cost; omega,u1⟩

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
    have a : compact n s (3*size n s) q := h
    obtain ⟨t,b,r⟩ := compileRun z bs q l a (by
      simp only [resume,eq,fit,next]
      exact e)
    simp only [resume,eq,next] at r
    refine ⟨t+1,?_,?_⟩
    · simp only [charged,Nat.mul_one]; omega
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
    ∃ t a z c, t ≤ 5*2^n + overhead n s ∧ a ≤ limitCalls n s ∧
      Run n s (.ready (startBits n s) bs) t a (.ready z []) ∧
      Driver.unpack n s z = .halt c ∧ result (solves n s bs) c := by
  obtain ⟨ok,b,l,c,f,e⟩ := machineSpec n s hn hs bs len
  have good : ∀ i, within n s (trace n s bs i).1 :=
    fun i => withinConfig _ _ _ _ (ok i).1 (ok i).2.1
  obtain ⟨t,a,eq,u,r⟩ := iterate (limit n s) _ _ _ good
  rw [Nat.zero_add] at eq
  have cap := Nat.le_trans (Nat.le_of_eq eq) b
  change Run _ _ _ _ _ (.ready _ (trace n s bs (limit n s)).2.1) at r
  rw [l] at r
  refine ⟨_,_,_,_,?_,cap,r,f,e⟩
  have w := Nat.mul_le_mul_left (cost n s) cap
  unfold limit at u
  unfold overhead; rw [Nat.add_mul]
  omega
end CircuitMachine
end MCSP
