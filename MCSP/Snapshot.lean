import MCSP.BitSpace
namespace MCSP.Snapshot
open Logic Binary
abbrev Words := List Nat

def seqW {α : Type} (p : α → Words) : List α → Words
  | [] => [0]
  | x::xs => 1::(p x ++ seqW p xs)

def Unique {α : Type} (p : α → Words) (x : α) :=
  ∀ y a b, p x ++ a = p y ++ b ↔ x = y ∧ a = b

theorem seqWUnique {α : Type} {p : α → Words} (h : ∀ x, Unique p x)
    (xs ys : List α) (a b : Words) :
    seqW p xs ++ a = seqW p ys ++ b ↔ xs = ys ∧ a = b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [seqW]
  | cons x xs ih =>
    cases ys <;> simp [seqW,List.append_assoc,show ∀ y a b, p x ++ a = p y ++ b ↔
      x = y ∧ a = b from h x,ih,and_assoc]

def opN : Op → Nat
  | .meet => 0
  | .join => 1
  | .eq => 2
  | .xor => 3

@[simp] theorem opEq (x y : Op) : opN x = opN y ↔ x = y := by cases x <;> cases y <;> simp [opN]
@[simp] theorem boolEq (x y : Bool) : x.toNat = y.toNat ↔ x = y := by cases x <;> cases y <;> decide

def pinW : Pin → Words
  | .c b => [0,b.toNat]
  | .y i => [1,i]
  | .u i => [2,i]

@[simp] theorem pinEq (x y : Pin) (a b : Words) :
    pinW x ++ a = pinW y ++ b ↔ x = y ∧ a = b := by
  cases x <;> cases y <;> simp [pinW]

mutual
def expr : F → Words
  | .pin p => 0 :: pinW p
  | .reg i => [1,i]
  | .gate o f g => 2 :: opN o :: (expr f ++ expr g)
  | .bank xs f => 3 :: (exprs xs ++ expr f)
def exprs : List F → Words
  | [] => [0]
  | x::xs => 1 :: (expr x ++ exprs xs)
end

@[simp] theorem exprEq (x y : F) (a b : Words) :
    expr x ++ a = expr y ++ b ↔ x = y ∧ a = b := by
  induction x using F.rec (motive_2 := fun xs => ∀ ys a b,
    exprs xs ++ a = exprs ys ++ b ↔ xs = ys ∧ a = b) generalizing y a b with
  | pin p | reg p => cases y <;> simp [expr]
  | gate o f g hf hg => cases y <;> simp [expr,List.append_assoc,hf,hg,and_assoc]
  | bank xs f hs hf => cases y <;> simp [expr,List.append_assoc,hs,hf,and_assoc]
  | nil => rename_i ys a b; cases ys <;> simp [exprs]
  | cons x xs hx hs =>
    rename_i ys a b
    cases ys <;> simp [exprs,List.append_assoc,hx,hs,and_assoc]

@[simp] theorem exprsEq (xs ys : List F) (a b : Words) :
    exprs xs ++ a = exprs ys ++ b ↔ xs = ys ∧ a = b := by
  induction xs generalizing ys a b with
  | nil => cases ys <;> simp [exprs]
  | cons x xs ih => cases ys <;> simp [exprs,List.append_assoc,ih,and_assoc]

def nums := seqW (fun i : Nat => [i])
def bitsW := seqW (fun x : Bool => [x.toNat])
def rowsW := seqW nums
def gateW (g : Gate) := [opN g.op,g.l,g.r]
def netW := seqW gateW

@[simp] theorem numsEq (x y a b : Words) : nums x ++ a = nums y ++ b ↔ x = y ∧ a = b :=
  seqWUnique (p:=fun i => [i]) (by intro i; unfold Unique; intros; simp) x y a b

@[simp] theorem bitsEq (x y : Bits) (a b : Words) : bitsW x ++ a = bitsW y ++ b ↔ x = y ∧ a = b :=
  seqWUnique (p:=fun i : Bool => [i.toNat]) (by intro i; unfold Unique; intros; simp) x y a b

@[simp] theorem rowsEq (x y : List Words) (a b : Words) :
    rowsW x ++ a = rowsW y ++ b ↔ x = y ∧ a = b :=
  seqWUnique (p:=nums) numsEq x y a b

@[simp] theorem netEq (x y : Net) (a b : Words) : netW x ++ a = netW y ++ b ↔ x = y ∧ a = b :=
  seqWUnique (p:=gateW) (by
    rintro ⟨o,i,j⟩ ⟨u,v,w⟩ a b
    simp [gateW,and_assoc]) x y a b
end MCSP.Snapshot

namespace MCSP.Snapshot
open Logic Binary
def taskW : Emit.Task → Words
  | .visit f r => 0 :: (expr f ++ nums r)
  | .scan r i => 1 :: i :: nums r
  | .push o => [2,opN o]
  | .layer xs r => 3 :: (exprs xs ++ nums r)
  | .cons => [4]
  | .use f => 5 :: expr f

def jobW : Print.Part → Words
  | .gates gs => 0 :: netW gs
  | .op o => [1,opN o]
  | .num k => [2,k]
  | .ones k => [3,k]

@[simp] theorem taskEq (x y : List Emit.Task) (a b : Words) :
    seqW taskW x ++ a = seqW taskW y ++ b ↔ x = y ∧ a = b :=
  seqWUnique (p:=taskW) (by
    intro s t u v
    cases s <;> cases t <;> simp [taskW,List.append_assoc,and_assoc,and_left_comm,and_comm]) x y a b

@[simp] theorem jobEq (x y : List Print.Part) (a b : Words) :
    seqW jobW x ++ a = seqW jobW y ++ b ↔ x = y ∧ a = b :=
  seqWUnique (p:=jobW) (by
    intro s t u v
    cases s <;> cases t <;> simp [jobW,List.append_assoc,and_assoc]) x y a b

def targetW : Tape.Target → Words
  | .first o => [0,opN o]
  | .second o b => [1,opN o,b.toNat]
  | .result => [2]

def returnW : Tape.Return → Words
  | .next => [0]
  | .operand o b => [1,opN o,b.toNat]
  | .append b => [2,b.toNat]

def modeW : Tape.Mode → Words
  | .start => [0]
  | .tag1 => [1]
  | .tag2 b => [2,b.toNat]
  | .seek t => 3 :: targetW t
  | .home r => 4 :: returnW r
  | .sweep b => [5,b.toNat]
  | .halt b => [6,b.toNat]

@[simp] theorem targetEq (s t : Tape.Target) (a b : Words) :
    targetW s ++ a = targetW t ++ b ↔ s = t ∧ a = b := by
  cases s <;> cases t <;> simp [targetW,and_assoc]

@[simp] theorem returnEq (s t : Tape.Return) (a b : Words) :
    returnW s ++ a = returnW t ++ b ↔ s = t ∧ a = b := by
  cases s <;> cases t <;> simp [returnW,and_assoc]

@[simp] theorem modeEq (s t : Tape.Mode) (a b : Words) :
    modeW s ++ a = modeW t ++ b ↔ s = t ∧ a = b := by
  cases s <;> cases t <;> simp [modeW,and_assoc]

def mainW : CircuitMachine.State → Words
  | .ready z _ => 0 :: (bitsW z ++ [0])
  | .build z _ m u st => 1 :: m :: u :: st.next :: (bitsW z ++
      (seqW taskW st.todo ++ (nums st.ids ++ (rowsW st.regs ++ (netW st.rev ++ [0])))))
  | .print z _ st => 2 :: (bitsW z ++ (seqW jobW st.jobs ++ (bitsW st.data ++ [0])))
  | .write z _ x y => 3 :: (bitsW z ++ (bitsW x ++ (bitsW y ++ [0])))
  | .clear z _ x b => 4 :: b.toNat :: (bitsW z ++ (bitsW x ++ [0]))

def record : Timed.Machine → Words
  | .main x => 0 :: mainW x
  | .work z _ st => 1 :: (bitsW z ++ (modeW st.mode ++ (bitsW st.prog ++
      (bitsW st.left ++ (bitsW st.right ++ [0])))))

def stream : Timed.Machine → Bits
  | .work _ bs _ | .main (.ready _ bs) | .main (.build _ bs _ _ _)
  | .main (.print _ bs _) | .main (.write _ bs _ _) | .main (.clear _ bs _ _) => bs

@[simp] theorem bitsOnly (x y : Bits) : bitsW x = bitsW y ↔ x = y := by
  simpa using bitsEq x y [] []
@[simp] theorem netOnly (x y : Net) : netW x = netW y ↔ x = y := by
  simpa using netEq x y [] []

theorem mainUnique (x y : CircuitMachine.State) (a : mainW x = mainW y)
    (b : stream (.main x) = stream (.main y)) : x = y := by
  cases x <;> cases y <;> simp [mainW,stream] at a b ⊢
  all_goals try exact ⟨a,b⟩
  all_goals try exact ⟨a.1,b,a.2⟩
  all_goals try exact ⟨a.2.1,b,a.2.2,a.1⟩
  · rename_i x _ _ _ _ y
    cases x; cases y; simp only [Emit.State.mk.injEq]; exact ⟨a.2.2.2.1,b,a.1,a.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2,a.2.2.1⟩
  · rename_i x _ _ y
    cases x; cases y; simp only [Print.State.mk.injEq]; exact ⟨a.1,b,a.2⟩

theorem unique (x y : Timed.Machine) (a : record x = record y)
    (b : stream x = stream y) : x = y := by
  cases x <;> cases y <;> simp [record] at a ⊢
  · exact mainUnique _ _ a b
  · simp only [stream] at b
    rename_i x _ _ y
    cases x; cases y; simp only [Tape.State.mk.injEq]; exact ⟨a.1,b,a.2⟩

def dump (x : Timed.Machine) := (record x).flatMap unary

theorem unaryUnique (x y : Words) (h : x.flatMap unary = y.flatMap unary) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp [unary] at h ⊢
  | cons i x ih =>
    cases y with
    | nil => simp [unary] at h
    | cons j y =>
      have e := congrArg unUnary h
      simp only [List.flatMap_cons,unaryRead,Prod.mk.injEq] at e
      rw [e.1,ih _ e.2]

theorem lossless (x y : Timed.Machine) (a : dump x = dump y) (b : stream x = stream y) :
    x = y := unique _ _ (unaryUnique _ _ a) b
end MCSP.Snapshot
