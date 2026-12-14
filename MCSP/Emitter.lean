import MCSP.Reduction
namespace MCSP.Logic
namespace Emit
inductive Task where
  | visit (f : F) (ctx : List Nat)
  | scan (ctx : List Nat) (i : Nat)
  | push (op : Op)
  | layer (xs : List F) (ctx : List Nat)
  | cons
  | use (f : F)

structure State where
  todo : List Task
  ids : List Nat
  regs : List (List Nat)
  rev : Net
  next : Nat

-- Pointers into an immutable expression / register list are retained on the stack.
-- In particular a register lookup walks one cons cell per transition.
def step (m n : Nat) : State → State
  | ⟨.visit (.pin p) _ ::ts,is,rs,g,b⟩ => ⟨ts,pinId m n p::is,rs,g,b⟩
  | ⟨.visit (.reg i) r::ts,is,rs,g,b⟩ => ⟨.scan r i::ts,is,rs,g,b⟩
  | ⟨.visit (.gate o x y) r::ts,is,rs,g,b⟩ =>
    ⟨.visit x r::.visit y r::.push o::ts,is,rs,g,b⟩
  | ⟨.visit (.bank xs y) r::ts,is,rs,g,b⟩ => ⟨.layer xs r::.use y::ts,is,rs,g,b⟩
  | ⟨.scan [] _::ts,is,rs,g,b⟩ => ⟨ts,0::is,rs,g,b⟩
  | ⟨.scan (i::_) 0::ts,is,rs,g,b⟩ => ⟨ts,i::is,rs,g,b⟩
  | ⟨.scan (_::r) (i+1)::ts,is,rs,g,b⟩ => ⟨.scan r i::ts,is,rs,g,b⟩
  | ⟨.push o::ts,j::i::is,rs,g,b⟩ => ⟨ts,b::is,rs,⟨o,i,j⟩::g,b+1⟩
  | ⟨.layer [] _::ts,is,rs,g,b⟩ => ⟨ts,is,[]::rs,g,b⟩
  | ⟨.layer (x::xs) r::ts,is,rs,g,b⟩ => ⟨.visit x r::.layer xs r::.cons::ts,is,rs,g,b⟩
  | ⟨.cons::ts,i::is,js::rs,g,b⟩ => ⟨ts,is,(i::js)::rs,g,b⟩
  | ⟨.use y::ts,is,js::rs,g,b⟩ => ⟨.visit y js::ts,is,rs,g,b⟩
  | x => x

def runFor (m n : Nat) (x : State) : Nat → State
  | 0 => x
  | t+1 => runFor m n (step m n x) t

def Path (m n : Nat) (x : State) (b : Nat) (y : State) :=
  ∃ t ≤ b, runFor m n x t = y

variable {m n a b c : Nat} {x y z : State}
theorem later (h : Path m n x a y) (l : a ≤ b) : Path m n x b y := by
  obtain ⟨i,e,u⟩ := h
  exact ⟨i,Nat.le_trans e l,u⟩

theorem unit (m n : Nat) (x : State) : Path m n x 1 (step m n x) := ⟨1,by omega,rfl⟩

theorem join (h : Path m n x a y) (l : Path m n y b z) : Path m n x (a+b) z := by
  obtain ⟨i,e,rfl⟩ := h
  obtain ⟨j,t,rfl⟩ := l
  refine ⟨i+j,by omega,?_⟩
  clear e
  induction i generalizing x with
  | zero => simp [runFor]
  | succ i ih => rw [Nat.succ_add,runFor,runFor,ih]

theorem scan (m n : Nat) (r : List Nat) (i : Nat) (ts : List Task) (is : List Nat)
    (rs : List (List Nat)) (g : Net) (b : Nat) :
    Path m n ⟨.scan r i::ts,is,rs,g,b⟩ (r.length+1) ⟨ts,idx r i::is,rs,g,b⟩ := by
  induction r generalizing i with
  | nil => exact unit _ _ _
  | cons j r ih =>
    cases i with
    | zero => exact later (unit _ _ _) (by simp)
    | succ i =>
      have h := join (unit m n ⟨.scan (j::r) (i+1)::ts,is,rs,g,b⟩) (ih i)
      exact later h (by simp; omega)

def nodeOK (m n d : Nat) (f : F) :=
  ∀ (r : List Nat) (ts : List Task) (is : List Nat) (rs : List (List Nat)) (g : Net)
    (b : Nat), r.length ≤ d → mass f ≤ d →
    let (u,i) := emit m n r b f
    Path m n ⟨.visit f r::ts,is,rs,g,b⟩ ((d+6)*mass f-2)
      ⟨ts,i::is,rs,u.reverse++g,b+u.length⟩

def layerOK (m n d : Nat) (xs : List F) :=
  ∀ (r : List Nat) (ts : List Task) (is : List Nat) (rs : List (List Nat)) (g : Net)
    (b : Nat), r.length ≤ d → volume xs ≤ d →
    let (u,js) := emitRow m n r b xs
    js.length = xs.length ∧ Path m n ⟨.layer xs r::ts,is,rs,g,b⟩ ((d+6)*volume xs+1)
      ⟨ts,is,js::rs,u.reverse++g,b+u.length⟩

theorem massPos (f : F) : 1 ≤ mass f := by cases f <;> simp [mass]
theorem volumeLower (xs : List F) : xs.length ≤ volume xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have := massPos x
    simp only [volume,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem slack (d : Nat) (f : F) : 2 ≤ (d+6)*mass f := by
  have := Nat.mul_le_mul_left (d+6) (massPos f)
  omega

theorem simulate (m n d : Nat) (f : F) : nodeOK m n d f := by
  induction f using F.rec (motive_2 := layerOK m n d) with
  | pin p =>
    intro r ts is rs g b l h
    simp only [emit,mass,Nat.mul_one]
    exact later (unit _ _ _) (by omega)
  | reg i =>
    intro r ts is rs g b l h
    simp only [emit,mass,Nat.mul_one]
    exact later (join (unit _ _ _) (scan m n r i ts is rs g b)) (by omega)
  | gate o x y hx hy =>
    intro r ts is rs g b l h
    rw [mass] at h
    specialize hx r (.visit y r::.push o::ts) is rs g b l (by omega)
    simp only [emit]
    generalize emit m n r b x = p at hx ⊢
    rcases p with ⟨u,i⟩
    specialize hy r (.push o::ts) (i::is) rs (u.reverse++g) (b+u.length) l (by omega)
    generalize emit m n r (b+u.length) y = p at hy ⊢
    rcases p with ⟨v,j⟩
    have t := join (join (join (unit m n ⟨.visit (.gate o x y) r::ts,is,rs,g,b⟩) hx) hy) (unit _ _ _)
    simp only [step] at t
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.append_assoc,
      List.nil_append,List.cons_append,List.length_append,List.length_cons,List.length_nil,
      ← Nat.add_assoc]
    refine later t ?_
    rw [mass,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    have := slack d x
    have := slack d y
    omega
  | bank xs y hx hy =>
    intro r ts is rs g b l h
    rw [bankMass] at h
    specialize hx r (.use y::ts) is rs g b l (by omega)
    simp only [emit]
    generalize emitRow m n r b xs = p at hx ⊢
    rcases p with ⟨u,js⟩
    obtain ⟨len,hx⟩ := hx
    have le : js.length ≤ d := by have := volumeLower xs; omega
    specialize hy js ts is rs (u.reverse++g) (b+u.length) le (by omega)
    generalize emit m n js (b+u.length) y = p at hy ⊢
    rcases p with ⟨v,j⟩
    have t := join (join (join (unit m n ⟨.visit (.bank xs y) r::ts,is,rs,g,b⟩) hx) (unit _ _ _)) hy
    simp only [List.reverse_append,List.append_assoc,List.length_append,← Nat.add_assoc]
    refine later t ?_
    rw [bankMass,Nat.mul_add,Nat.mul_add,Nat.mul_one]; omega
  | nil =>
    intro r ts is rs g b l h
    simp only [emitRow,volume,List.map_nil,List.sum_nil,Nat.mul_zero]
    exact ⟨rfl,unit _ _ _⟩
  | cons x xs hx hy =>
    intro r ts is rs g b l h
    have eq : volume (x::xs) = mass x + volume xs := by simp [volume]
    rw [eq] at h
    specialize hx r (.layer xs r::.cons::ts) is rs g b l (by omega)
    simp only [emitRow]
    generalize emit m n r b x = p at hx ⊢
    rcases p with ⟨u,i⟩
    specialize hy r (.cons::ts) (i::is) rs (u.reverse++g) (b+u.length) l (by omega)
    generalize emitRow m n r (b+u.length) xs = p at hy ⊢
    rcases p with ⟨v,js⟩
    obtain ⟨len,hy⟩ := hy
    have t := join (join (join (unit m n ⟨.layer (x::xs) r::ts,is,rs,g,b⟩) hx) hy) (unit _ _ _)
    simp only [step] at t
    simp only [List.reverse_append,List.append_assoc,List.length_append,List.length_cons,len,← Nat.add_assoc]
    refine ⟨trivial,later t ?_⟩
    rw [eq,Nat.mul_add]
    have := slack d x
    omega

def init (m n : Nat) (f : F) : State := ⟨[.visit f []],[],[],[],2+m+n⟩

theorem builds (m n d : Nat) (f : F) (h : mass f ≤ d) :
    let c := build m n f
    Path m n (init m n f) ((d+6)*d)
      ⟨[],[c.out],[],c.net.reverse,2+m+n+c.net.length⟩ := by
  have t := simulate m n d f [] [] [] [] [] (2+m+n) (Nat.zero_le _) h
  simp only [List.append_nil] at t
  exact later t (Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ h))
end Emit
end MCSP.Logic
