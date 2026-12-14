import MCSP.Flatten
namespace MCSP.Logic
open Streaming Binary

def volume (fs : List F) := (fs.map mass).sum
theorem bankMass (row : List F) (out : F) :
    mass (.bank row out) = volume row + mass out + 1 := by rw [mass]; rfl

variable {α : Type}
theorem mapCost (xs : List α) (f : α → F) (b t : Nat) (l : xs.length ≤ b)
    (h : ∀ x ∈ xs, mass (f x) ≤ t) : volume (xs.map f) ≤ b*t := by
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ l)
  induction xs generalizing b with
  | nil => simp [volume]
  | cons x xs ih =>
    have tail := ih b (by simp at l; omega) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [volume,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    have := h x (by simp)
    omega

theorem allCost (xs : List α) (f : α → F) (b t : Nat) (l : xs.length ≤ b)
    (h : ∀ x ∈ xs, mass (f x) ≤ t) : mass (allF xs f) ≤ b*(t+1)+1 := by
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
  induction xs generalizing b with
  | nil => simp [allF,C,mass]
  | cons x xs ih =>
    have tail := ih b (by simp at l; omega) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (by simp)
    simp only [allF,List.foldr_cons,A,mass,List.length_cons,Nat.succ_mul] at tail ⊢
    omega

theorem anyCost (xs : List α) (f : α → F) (b t : Nat) (l : xs.length ≤ b)
    (h : ∀ x ∈ xs, mass (f x) ≤ t) : mass (anyF xs f) ≤ b*(t+1)+1 := by
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ l) 1)
  induction xs generalizing b with
  | nil => simp [anyF,C,mass]
  | cons x xs ih =>
    have tail := ih b (by simp at l; omega) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have := h x (by simp)
    simp only [anyF,List.foldr_cons,O,mass,List.length_cons,Nat.succ_mul] at tail ⊢
    omega

theorem digits (z : Bus) (i : Nat) : mass (digit z i) = 4*z.length+1 := by
  induction z generalizing i with
  | nil => simp [digit,C,mass]
  | cons p z ih => simp [digit,A,E,C,mass,ih]; omega

theorem numbers (z : Bus) (i : Nat) : mass (numEq z i) = 4*z.length+1 := by
  simp [numEq,digits]

def pickP (b : Nat) := b*(4*b+4)+1
def slotP (b : Nat) := 10*pickP b+40*b+64
def walkP (b : Nat) := b*(2*slotP b+b+2)+4*b+2*pickP b+8
def parseP (b : Nat) := b*(walkP b+5*b+8+1)+4
def consistentP (b : Nat) := 2*parseP b + b*(parseP b+2+1)+3
def panelP (b : Nat) := b*(b*(parseP b+4)+1)+b+2

variable {n s b : Nat}
theorem pickCost (x : Bus) (m : Nat) (a : x.length ≤ b) (h : m ≤ b) :
    mass (chooseWire x m).ok ≤ pickP b ∧ mass (chooseWire x m).bit ≤ pickP b := by
  constructor <;> apply anyCost _ _ b (4*b+3) (by simpa) <;>
    intro i _ <;> simp only [A,mass,numbers] <;> omega

theorem slotCost (w m : Nat) (z : Bus) (h : z.length ≤ b) (l : m ≤ b) :
    mass (newGate w m z).ok ≤ slotP b ∧ mass (newGate w m z).bit ≤ slotP b := by
  obtain ⟨x,y⟩ := pickCost ((z.drop 2).take w) m (by simp; omega) l
  obtain ⟨u,v⟩ := pickCost ((z.drop (2+w)).take w) m (by simp; omega) l
  simp only [newGate,combineGate,mux,A,O,N,X,C,mass,numbers,List.length_take,List.length_drop,slotP]
  constructor <;> omega

theorem extendCost (m : Nat) (p : F) :
    volume (regs m ++ [p]) ≤ m*1 + mass p := by
  have h : volume (regs m) ≤ m*1 :=
    mapCost _ _ _ _ (by simp) (fun i _ => by simp [mass])
  change total (regs m ++ [p]) mass ≤ _
  rw [total_append]; exact Nat.add_le_add h (by simp [total])

theorem walkCost (w : Nat) (out z : Bus) (m k : Nat) (v : Bool)
    (lo : out.length ≤ b) (lz : z.length ≤ b) (lm : m+k ≤ b) :
    mass (walk w out z m v k) ≤ k*(2*slotP b+b+2)+4*b+2*pickP b+8 := by
  induction k generalizing m z with
  | zero =>
    obtain ⟨a,c⟩ := pickCost out m lo lm
    have h := allCost z (fun i => N (.pin i)) b 3 lz (fun _ _ => by simp [N,X,C,mass])
    rw [walk]
    simp only [A,E,C,mass]
    omega
  | succ k ih =>
    have t := ih (z.drop (2+2*w)) (m+1) (by simp; omega) (by omega)
    obtain ⟨a,c⟩ := slotCost w m z lz (by omega)
    have g := extendCost m (newGate w m z).bit
    rw [walk]
    simp only [A,mass.eq_3,bankMass,Nat.succ_mul k,Nat.mul_one] at g ⊢
    omega

structure Room (n s b : Nat) : Prop where
  base : n+2+s ≤ b
  code : 3*size n s ≤ b
  panel : K n + 1 ≤ b
  slots : K n*size n s ≤ b
  copies : tDim n (size n s) ≤ b
  target : dim n s+2 ≤ b
  hashes : count n s ≤ b

theorem parseCost (v : Room n s b) (c a : Bus) (x : Bool) (lc : c.length ≤ b) (la : a.length ≤ b) :
    mass (parseF n s c a x) ≤ parseP b := by
  have base := v.base
  let w := width n s
  have pa := mapCost a F.pin b 1 la (fun _ _ => by simp [mass])
  change volume (pins a) ≤ b*1 at pa
  have vs : volume (C false::C true::pins a) ≤ b+2 := by
    simp only [volume,List.map_cons,List.sum_cons,C,mass] at pa ⊢
    omega
  let f := fun k => A (numEq (c.take w) k) (.bank (C false::C true::pins a)
      (walk w ((c.drop w).take w) (c.drop (2*w)) (n+2) x k))
  have t : mass (anyF (List.range (s+1)) f) ≤ b*(walkP b+5*b+8+1)+1 := by
    apply anyCost _ _ _ _ (by simp; omega)
    intro k hk
    rw [List.mem_range] at hk
    have l := walkCost w ((c.drop w).take w) (c.drop (2*w)) (n+2) k x
      (b:=b) (by simp; omega) (by simp; omega) (by omega)
    have le := Nat.mul_le_mul_right (2*slotP b+b+2) (show k ≤ b by omega)
    simp only [f,A,mass.eq_3,bankMass,numbers,List.length_take,walkP]
    omega
  change mass (A (C _) (anyF _ f)) ≤ _
  simp only [A,C,mass,parseP]
  omega

theorem knownLen (n i : Nat) : (known n i).length = n := by simp [known,lit]
theorem validCost (v : Room n s b) (c : Bus) (lc : c.length ≤ b) :
    mass (validF n s c) ≤ 2*parseP b+1 := by
  have le : (known n 0).length ≤ b := by rw [knownLen]; have := v.base; omega
  have a := parseCost v c _ true lc le
  have d := parseCost v c _ false lc le
  simp only [validF,O,mass]; omega

theorem consistentCost (v : Room n s b) (es : Errors) (c : Bus) (lc : c.length ≤ b)
    (l : es.length ≤ b) : mass (consistentF n s es c) ≤ consistentP b := by
  have a := validCost v c lc
  have d := allCost es (fun p => E (parseF n s c (known n p.1) true) (C p.2)) b (parseP b+2)
    l (fun p _ => by
      have z := parseCost v c (known n p.1) true lc (by rw [knownLen]; have := v.base; omega)
      simp only [E,mass,C]; omega)
  simp only [consistentF,A,mass,consistentP]
  omega
end MCSP.Logic
