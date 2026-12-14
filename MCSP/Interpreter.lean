import MCSP.Logic
namespace MCSP.Logic
open Binary

def pins (xs : Bus) := xs.map F.pin
def regs (m : Nat) := (List.range m).map F.reg
def row (e : Env) (r : Bits) (xs : List F) := xs.map (run e r)
@[simp] theorem rowPins (e : Env) (r : Bits) (xs : Bus) :
    row e r (pins xs) = bits e xs := by simp [row,pins,bits,Function.comp_def,run]
@[simp] theorem rowRegs (e : Env) (r : Bits) :
    row e r (regs r.length) = r := by
  apply List.ext_getElem
  · simp [row,regs]
  · intro i h j; simp [row,regs,run,j]
@[simp] theorem rowLength (e : Env) (r : Bits) (xs : List F) :
    (row e r xs).length = xs.length := by simp [row]
theorem bankEq (e : Env) (r : Bits) (xs : List F) (out : F) :
    run e r (.bank xs out) = run e (row e r xs) out := by rw [run]; rfl

-- A decoder returns separate wires for validity and value.
structure PairF where
  ok : F
  bit : F

def PairF.eval (e : Env) (r : Bits) (p : PairF) : Option Bool :=
  if run e r p.ok then some (run e r p.bit) else none

def chooseWire (idx : Bus) (m : Nat) : PairF :=
  let ids := List.range m
  ⟨anyF ids (numEq idx),anyF ids (fun i => A (numEq idx i) (.reg i))⟩

theorem chooseSpec (e : Env) (r : Bits) (idx : Bus) :
    PairF.eval e r (chooseWire idx r.length) = r[number (bits e idx)]? := by
  have a : run e r (chooseWire idx r.length).ok = true ↔ number (bits e idx) < r.length := by
    simp [chooseWire,runAny,List.any_eq_true,numSpec]
  unfold PairF.eval
  by_cases h : number (bits e idx) < r.length
  · rw [if_pos (a.mpr h),List.getElem?_eq_getElem h]
    apply congrArg some
    apply Bool.eq_iff_iff.mpr
    simp only [chooseWire,runAny,List.any_eq_true,List.mem_range,rA,numSpec,
      Bool.and_eq_true,decide_eq_true_eq,run]
    constructor
    · rintro ⟨_,_,rfl,u⟩; simpa [h] using u
    · exact fun u => ⟨_,h,rfl,by simpa [h] using u⟩
  · rw [if_neg (mt a.mp h),List.getElem?_eq_none (by omega)]

def combineGate (op b : Bus) (x y : PairF) : PairF :=
  let u := numEq op 0
  let v := numEq op 1
  let t := numEq op 2
  ⟨A x.ok (O (A (O u v) y.ok) (A t (numEq b 0))),
   mux u (A x.bit y.bit) (mux v (O x.bit y.bit) (N x.bit))⟩

theorem combineSpec (e : Env) (r : Bits) (op b : Bus) (x y : PairF) :
    PairF.eval e r (combineGate op b x y) =
    (do let v ← PairF.eval e r x
        match number (bits e op) with
        | 0 => return v && (← PairF.eval e r y)
        | 1 => return v || (← PairF.eval e r y)
        | 2 => if number (bits e b) = 0 then return !v else none
        | _ => none) := by
  simp only [combineGate,PairF.eval,rA,rO,rN,rMux,numSpec]
  generalize number (bits e op) = j
  cases j with
  | zero => cases run e r x.ok <;> cases run e r y.ok <;> simp
  | succ j =>
    cases j with
    | zero => cases run e r x.ok <;> cases run e r y.ok <;> simp
    | succ j =>
      cases j with
      | zero => cases run e r x.ok <;> by_cases t : number (bits e b) = 0 <;> simp [t]
      | succ j => cases run e r x.ok <;> simp

def newGate (w m : Nat) (z : Bus) :=
  let b := (z.drop (2+w)).take w
  combineGate (z.take 2) b (chooseWire ((z.drop 2).take w) m) (chooseWire b m)

theorem newSpec (e : Env) (r : Bits) (w : Nat) (z : Bus) :
    PairF.eval e r (newGate w r.length z) =
    gateValue (number ((bits e z).take 2)) (number (((bits e z).drop 2).take w))
      (number (((bits e z).drop (2+w)).take w)) r := by
  simp only [newGate,combineSpec,chooseSpec,bitsTake,bitsDrop,gateValue] <;> rfl

def walk (w : Nat) (out : Bus) (z : Bus) (m : Nat) (b : Bool) : Nat → F
  | 0 =>
    let p := chooseWire out m
    A (allF z (fun i => N (.pin i))) (A p.ok (E p.bit (C b)))
  | k+1 =>
    let p := newGate w m z
    A p.ok (.bank (regs m ++ [p.bit]) (walk w out (z.drop (2+2*w)) (m+1) b k))

theorem rowExtend (e : Env) (r : Bits) (x : F) :
    row e r (regs r.length ++ [x]) = r ++ [run e r x] := by
  simp only [row,List.map_append,List.map_cons,List.map_nil]
  rw [show (regs r.length).map (run e r) = r from rowRegs _ _]

theorem walkSpec (e : Env) (r : Bits) (w : Nat) (out z : Bus) (b : Bool) (k : Nat) :
    run e r (walk w out z r.length b k) = true ↔
      slots w (number (bits e out)) (bits e z) r k = some b := by
  induction k generalizing z r with
  | zero =>
    have h := chooseSpec e r out
    unfold PairF.eval at h
    have eq : run e r (allF z (fun i => N (.pin i))) = zeros (bits e z) := by
      simp [runAll,zeros,bits,List.all_map,Function.comp_def,run,N,X,C,Op.run,val]
    rw [walk,rA,eq,rA,rE,rC,slots,← h]
    cases zeros (bits e z) <;> cases run e r (chooseWire out r.length).ok <;> simp
  | succ k ih =>
    have h := newSpec e r w z
    unfold PairF.eval at h
    rw [walk,rA,bankEq,rowExtend,slots,← h]
    cases v : run e r (newGate w r.length z).ok with
    | false => simp
    | true =>
      have t := ih (r ++ [run e r (newGate w r.length z).bit]) (z.drop (2+2*w))
      simp only [bitsDrop,List.length_append,List.length_cons,List.length_nil] at t
      simpa using t

def parseF (n s : Nat) (c addr : Bus) (b : Bool) :=
  let w := width n s
  A (C (decide (c.length = size n s))) (anyF (List.range (s+1)) fun k =>
    A (numEq (c.take w) k) (.bank (C false::C true::pins addr)
      (walk w ((c.drop w).take w) (c.drop (2*w)) (n+2) b k)))

def represents (e : Env) (n : Nat) (x : Bus) (i : Nat) :=
  bits e x = (List.range n).map i.testBit

theorem parseSpec (e : Env) (r : Bits) (n s : Nat) (c addr : Bus) (i : Nat) (b : Bool)
    (h : represents e n addr i) :
    run e r (parseF n s c addr b) = true ↔ parse n s (bits e c) i = some b := by
  have step (k : Nat) :
      run e r (.bank (C false::C true::pins addr)
        (walk (width n s) ((c.drop (width n s)).take (width n s))
          (c.drop (2*width n s)) (n+2) b k)) = true ↔
      slots (width n s) (number (((bits e c).drop (width n s)).take (width n s)))
        ((bits e c).drop (2*width n s)) ([false,true] ++ (List.range n).map i.testBit) k = some b := by
    have a : row e r (C false::C true::pins addr) = [false,true] ++ (List.range n).map i.testBit := by
      change run e r (C false) :: run e r (C true) :: row e r (pins addr) = _
      rw [rC,rC,rowPins,h]; rfl
    rw [bankEq,a,show n+2 = ([false,true] ++ (List.range n).map i.testBit).length by simp,
      walkSpec,bitsDrop,bitsTake,bitsDrop]
  simp only [parseF,rA,rC,runAny,List.any_eq_true,List.mem_range,Bool.and_eq_true,
    step,numSpec,bitsTake,decide_eq_true_eq,parse,bitsLen]
  rw [show ∀ (a : Nat) (P : Nat → Prop), (∃ k, k < s+1 ∧ a=k ∧ P k) ↔ a ≤ s ∧ P a by
        intro a P; constructor
        · rintro ⟨_,l,rfl,p⟩; exact ⟨by omega,p⟩
        · rintro ⟨l,p⟩; exact ⟨a,by omega,rfl,p⟩]
  split <;> simp_all
  intro a b; omega
end MCSP.Logic
