import MCSP.WorkTape
namespace MCSP
open Logic Binary Streaming Driver Growth

namespace Predictor
def cap (n s : Nat) := 2+panelP (roof n s)
def lengthBound (d : Nat) := d*(2*d+5)+d+1
def form (n s : Nat) (x : Bits) (i : Nat) := panelF n s (lit x) (known n i)
def circuit (n s : Nat) (x : Bits) (i : Nat) := build 0 0 (form n s x i)
def prepare (n s : Nat) (x : Bits) (i : Nat) := Tape.input (circuit n s x i) [] []

theorem formulaBound (n s : Nat) (x : Bits) (i : Nat) :
    mass (form n s x i) ≤ panelP (roof n s) := by
  exact Logic.panelCost (room n s) _ _ (by rw [knownLen]; have := (room n s).base; omega)

theorem buildZero (f : F) :
    (build 0 0 f).m = 0 ∧ (build 0 0 f).n = 0 ∧
    (build 0 0 f).eval [] [] = Logic.run ⟨[],[]⟩ [] f :=
  ⟨rfl,rfl,(flatCorrect [] [] f).2.2⟩

theorem sized (c : Circuit) (d : Nat) (l : c.valid) (h : 2+c.m+c.n+c.net.length ≤ d) :
    (Tape.input c [] []).prog.length ≤ lengthBound d := by
  change (Tape.listing c.net c.out).length ≤ _
  have u := l.2
  have t := Tape.listingSize c.net c.out d (2+c.m+c.n) l.1 h (by omega)
  have := Nat.mul_le_mul_right (2*d+5) (show c.net.length ≤ d by omega)
  unfold lengthBound; omega

theorem compute (n s : Nat) (x : Bits) (i : Nat) :
    (prepare n s x i).prog.length ≤ lengthBound (cap n s) ∧
      ∃ t ≤ Tape.bound (cap n s), ∃ a b, Tape.Trace (cap n s) (prepare n s x i) t
        ⟨.halt (predAt n s x i),[],a,b⟩ := by
  let c := circuit n s x i
  have l : c.valid ∧ c.net.length ≤ mass (form n s x i) := buildCost _ _ _
  have r := formulaBound n s x i
  have z : c.m = 0 ∧ c.n = 0 ∧ c.eval [] [] = Logic.run ⟨[],[]⟩ [] (form n s x i) :=
    buildZero (form n s x i)
  obtain ⟨hm,hn,a⟩ := z
  have h : 2+c.m+c.n+c.net.length ≤ cap n s := by unfold cap; omega
  rw [form,panelSpec _ _ _ _ _ _ i (knownOK _ _ _),mapLit] at a
  have y := (Tape.circuitRun c [] [] _ l.1 hm.symm hn.symm h).2
  rw [a] at y
  refine ⟨?_,y⟩
  exact sized c _ l.1 h

theorem capPoly : Poly cap := by
  have b := roofPoly
  have four := mul (const 4) b
  have p : Poly (fun n s => pickP (roof n s)) :=
    add (mul b (add four (const 4))) (const 1)
  have t : Poly (fun n s => slotP (roof n s)) :=
    add (add (mul (const 10) p) (mul (const 40) b)) (const 64)
  have w : Poly (fun n s => walkP (roof n s)) :=
    add (add (add (mul b (add (add (mul (const 2) t) b) (const 2))) four)
      (mul (const 2) p)) (const 8)
  have x : Poly (fun n s => parseP (roof n s)) :=
    add (mul b (add (add (add w (mul (const 5) b)) (const 8)) (const 1))) (const 4)
  exact add (const 2) (add (add (mul b (add (mul b (add x (const 4))) (const 1))) b) (const 2))

def delay (n s : Nat) := Tape.bound (cap n s)+2
theorem delayPoly : Poly delay :=
  add (add (add (mul capPoly (add (mul (const 6) capPoly) (const 3))) capPoly) (const 2)) (const 2)
theorem lengthPoly : Poly (fun n s => lengthBound (cap n s)) :=
  add (add (mul capPoly (add (mul (const 2) capPoly) (const 5))) capPoly) (const 1)
end Predictor

namespace Timed
open CircuitMachine
inductive Machine where
  | main (x : CircuitMachine.State)
  | work (z bs : Bits) (st : Tape.State)

def store (n s : Nat) (z bs : Bits) (v : Bool) :=
  match Driver.unpack n s z,bs with
  | .wait (.live i h x),b::xs =>
    let m := if v = b then Mode.wait (.live (i+1) h x) else Mode.check (i+1) ((i,b,x)::h)
    Machine.main (.ready (pack n s m) xs)
  | _,_ => .main (.ready z bs)

def tick (n s : Nat) : Machine → Machine
  | .work z bs st =>
    match st.mode with
    | .halt v => store n s z bs v
    | _ => .work z bs (Tape.step st)
  | .main (.ready z bs) =>
    match Driver.unpack n s z,bs with
    | .wait (.live i _ x),_::_ => .work z bs (Predictor.prepare n s x i)
    | _,_ => .main (CircuitMachine.tick n s (.ready z bs))
  | .main x => .main (CircuitMachine.tick n s x)

def calls : Machine → Nat
  | .main x => charge x
  | .work .. => 0

def safeAt (n s : Nat) : Machine → Prop
  | .main x => fit n s x
  | .work z _ st => z.length ≤ Driver.capacity n s ∧ Tape.cells st ≤ Predictor.cap n s ∧
    st.prog.length ≤ Predictor.lengthBound (Predictor.cap n s)

inductive Path (n s : Nat) : Machine → Nat → Nat → Machine → Prop where
  | idle {x} : safeAt n s x → Path n s x 0 0 x
  | step {x y t k} : safeAt n s x → Path n s (tick n s x) t k y →
      Path n s x (t+1) (calls x + k) y

theorem smaller (st : Tape.State) : (Tape.step st).prog.length ≤ st.prog.length := by
  unfold Tape.step
  split <;> simp

variable {n s : Nat}

theorem lift {st : Tape.State} {v : Bool} {t : Nat} {a b : Bits}
    (z bs : Bits) (l : z.length ≤ Driver.capacity n s)
    (h : Tape.Trace (Predictor.cap n s) st t ⟨.halt v,[],a,b⟩)
    (u : st.prog.length ≤ Predictor.lengthBound (Predictor.cap n s))
    {y : Machine} {j k : Nat} (r : Path n s (store n s z bs v) j k y) :
    ∃ i ≤ t+1+j, Path n s (.work z bs st) i k y := by
  generalize e : (⟨.halt v,[],a,b⟩ : Tape.State) = goal at h
  induction h with
  | idle c =>
    subst_vars
    refine ⟨j+1,by omega,?_⟩
    simpa only [calls,Nat.zero_add] using Path.step (x:=.work z bs _) (k:=k) (n:=n) (s:=s) ⟨l,c,u⟩ r
  | @tick x y t c _ ih =>
    have ok : safeAt n s (.work z bs x) := ⟨l,c,u⟩
    obtain ⟨i,hi,g⟩ := ih (Nat.le_trans (smaller _) u) e
    cases x with
    | mk mode p left right =>
      cases mode
      case halt => exact ⟨i,by omega,g⟩
      all_goals
        refine ⟨i+1,by omega,?_⟩
        simpa only [calls,Nat.zero_add] using Path.step (k:=k) ok g

theorem simulate {x y : CircuitMachine.State} {t a : Nat} (r : Run n s x t a y) :
    ∃ j ≤ t*Predictor.delay n s, Path n s (.main x) j a (.main y) := by
  induction r with
  | zero h => exact ⟨0,by simp,.idle h⟩
  | @step x t a y h _ ih =>
    obtain ⟨j,l,g⟩ := ih
    have single (e : tick n s (.main x) = .main (CircuitMachine.tick n s x)) :
        ∃ k ≤ (t+1)*Predictor.delay n s,
          Path n s (.main x) k (charge x+a) (.main y) := by
      refine ⟨j+1,?_,Path.step (k:=a) (show safeAt n s (.main x) from h) ?_⟩
      · rw [Nat.succ_mul]; unfold Predictor.delay at *; omega
      rw [e]; exact g
    cases x with
    | build | print | write | clear => exact single rfl
    | ready z bs =>
      cases e : Driver.unpack n s z with
      | check | range | panel | test | output | halt => exact single (by simp [tick,e])
      | wait st =>
        cases st with
        | dead => exact single (by simp [tick,e])
        | live i hist x =>
          cases bs with
          | nil => exact single (by simp [tick,e])
          | cons b bs =>
            obtain ⟨u,p,hp,a1,b1,r⟩ := Predictor.compute n s x i
            have eq : store n s z (b::bs) (predAt n s x i) =
                .main (CircuitMachine.tick n s (.ready z (b::bs))) := by
              simp only [store,e,CircuitMachine.tick,instr,CircuitMachine.resume,next]
            rw [← eq] at g
            obtain ⟨k,hk,v⟩ := lift z (b::bs) h.1 r u g
            refine ⟨k+1,?_,Path.step (k:=a) (x:=.main (.ready z (b::bs))) h ?_⟩
            · rw [Nat.succ_mul]; unfold Predictor.delay at *; omega
            · simpa only [tick,e] using v
end Timed
end MCSP
