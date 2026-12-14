import MCSP.Verified

namespace MCSP.Logic
open Binary Streaming
structure Env where
  y : Bits
  u : Bits

inductive Pin where
  | c (b : Bool)
  | y (i : Nat)
  | u (i : Nat)

abbrev Bus := List Pin
def val (e : Env) : Pin → Bool
  | .c b => b
  | .y i => e.y[i]?.getD false
  | .u i => e.u[i]?.getD false

def bits (e : Env) (x : Bus) := x.map (val e)
def lit (x : Bits) := x.map Pin.c

inductive Op where
  | meet | join | eq | xor
def Op.run : Op → Bool → Bool → Bool
  | .meet => (· && ·)
  | .join => (· || ·)
  | .eq => (· == ·)
  | .xor => (· ^^ ·)

-- A layer computes fresh wires in parallel from the previous bank.
-- Banks are lexical. Each branch sees only its own incoming wires.
inductive F where
  | pin (p : Pin)
  | reg (i : Nat)
  | gate (op : Op) (a b : F)
  | bank (row : List F) (out : F)

def run (e : Env) (r : Bits) : F → Bool
  | .pin p => val e p
  | .reg i => r[i]?.getD false
  | .gate op a b => op.run (run e r a) (run e r b)
  | .bank row out => run e (row.map (fun x => run e r x)) out

def mass : F → Nat
  | .pin _ | .reg _ => 1
  | .gate _ a b => mass a + mass b + 1
  | .bank row out => (row.map (fun x => mass x)).sum + mass out + 1

def C (b : Bool) := F.pin (.c b)
def A := F.gate .meet
def O := F.gate .join
def E := F.gate .eq
def X := F.gate .xor
def N (a : F) := X a (C true)
def mux (a b c : F) := O (A a b) (A (N a) c)

variable {α : Type}
def allF (xs : List α) (f : α → F) :=
  xs.foldr (fun x y => A (f x) y) (C true)
def anyF (xs : List α) (f : α → F) :=
  xs.foldr (fun x y => O (f x) y) (C false)

@[simp] theorem rC (e : Env) (r : Bits) (b : Bool) : run e r (C b) = b := by simp [C,A,O,E,X,run,Op.run,val]
@[simp] theorem rA (e : Env) (r : Bits) (a b : F) : run e r (A a b) = (run e r a && run e r b) := by simp [C,A,O,E,X,run,Op.run,val]
@[simp] theorem rO (e : Env) (r : Bits) (a b : F) : run e r (O a b) = (run e r a || run e r b) := by simp [C,A,O,E,X,run,Op.run,val]
@[simp] theorem rE (e : Env) (r : Bits) (a b : F) : run e r (E a b) = (run e r a == run e r b) := by simp [C,A,O,E,X,run,Op.run,val]
@[simp] theorem rX (e : Env) (r : Bits) (a b : F) : run e r (X a b) = (run e r a ^^ run e r b) := by simp [C,A,O,E,X,run,Op.run,val]
@[simp] theorem rN (e : Env) (r : Bits) (a : F) : run e r (N a) = !run e r a := by simp [N]
@[simp] theorem rMux (e : Env) (r : Bits) (a b c : F) :
    run e r (mux a b c) = if run e r a then run e r b else run e r c := by
  simp only [mux,rO,rA,rN]; cases run e r a <;> simp

theorem runAll (e : Env) (r : Bits) (xs : List α) (f : α → F) :
    run e r (allF xs f) = xs.all (fun a => run e r (f a)) := by
  induction xs with
  | nil => simp [allF]
  | cons a xs ih => simp [allF] at ih ⊢; exact congrArg (fun y => run e r (f a) && y) ih

theorem runAny (e : Env) (r : Bits) (xs : List α) (f : α → F) :
    run e r (anyF xs f) = xs.any (fun a => run e r (f a)) := by
  induction xs with
  | nil => simp [anyF]
  | cons a xs ih => simp [anyF] at ih ⊢; exact congrArg (fun y => run e r (f a) || y) ih

@[simp] theorem mapLit (e : Env) (x : Bits) : bits e (lit x) = x := by
  simp [bits,lit,Function.comp_def,val]
@[simp] theorem bitsTake (e : Env) (z : Bus) (n : Nat) :
    bits e (z.take n) = (bits e z).take n := by simp [bits]
@[simp] theorem bitsDrop (e : Env) (z : Bus) (n : Nat) :
    bits e (z.drop n) = (bits e z).drop n := by simp [bits]
@[simp] theorem bitsLen (e : Env) (z : Bus) : (bits e z).length = z.length := by simp [bits]

-- Compare a big-endian field to an integer. High bits left after the last pin
-- make the comparison fail, so out-of-range references never wrap.
def digit : Bus → Nat → F
  | [], i => C (decide (i=0))
  | p::ps, i => A (E (.pin p) (C (decide (i%2=1)))) (digit ps (i/2))

theorem digitSpec (e : Env) (r : Bits) (z : Bus) (i : Nat) :
    run e r (digit z i) = decide (decodeNat (bits e z) = i) := by
  induction z generalizing i with
  | nil => simp [digit,bits,decodeNat,eq_comm]
  | cons p z ih =>
    rw [digit,rA,rE,rC,ih]
    rw [run]
    change ((val e p == _) && _) = decide (decodeNat (val e p :: bits e z) = i)
    rw [decodeNat]
    apply Bool.eq_iff_iff.mpr
    cases val e p <;> simp <;> omega

def numEq (z : Bus) (i : Nat) := digit z.reverse i
theorem numSpec (e : Env) (r : Bits) (z : Bus) (i : Nat) :
    run e r (numEq z i) = decide (number (bits e z) = i) := by
  rw [numEq,digitSpec,← Gates.reversed]
  simp [bits]
end MCSP.Logic
