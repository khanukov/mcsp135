import MCSP.Padding

namespace MCSP.Logic
open Streaming Binary

def grab {α : Type} (f : Nat → α) (step : Nat) (o : Nat) : Nat → List α
  | 0 => []
  | k+1 => f o :: grab f step (o+step) k

@[simp] theorem grabLength {α : Type} (f : Nat → α) (d o k : Nat) :
    (grab f d o k).length = k := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => simp [grab,ih]

theorem fromGrab {α : Type} (f : Nat → α) (d o k : Nat) (x : α) (h : x ∈ grab f d o k) :
    ∃ i, x = f i := by
  induction k generalizing o with
  | zero => contradiction
  | succ k ih =>
    rw [grab,List.mem_cons] at h
    exact h.elim (fun a => ⟨_,a⟩) (ih _)

theorem getGrid {α β : Type} (f : Nat → α) (d : Nat) (v : α → β) (a : Format β)
    (z : Bits) (h : ∀ i, a.get (z.drop i) = (v (f i),z.drop (i+d))) (o k : Nat) :
    (vec k a).get (z.drop o) = ((grab f d o k).map v,z.drop (o+k*d)) := by
  change getMany a _ _ = _
  induction k generalizing o with
  | zero => simp [getMany,grab]
  | succ k ih =>
    simp only [grab,List.map_cons,getMany,h,ih,Nat.succ_mul]
    rw [show o+d+k*d = o+(k*d+d) by omega]

def lane (p : Nat → Pin) (d o : Nat) := grab p 1 o d

theorem fieldGrid (e : Env) (p : Nat → Pin) (z : Bits)
    (h : ∀ i, val e (p i) = z[i]?.getD false) (d o : Nat) :
    (raw d).get (z.drop o) = (bits e (lane p d o),z.drop (o+d)) := by
  have step (i : Nat) : bit.get (z.drop i) = (val e (p i),z.drop (i+1)) := by
    simp [bit,h,List.headD_eq_head?_getD]
  simpa only [Nat.mul_one] using getGrid p 1 (val e) bit z step o d

def square (p : Nat → Pin) (d k o : Nat) := grab (lane p d) d o k
def cube (d k h o : Nat) := grab (square Pin.y d k) (k*d) o h

theorem rectGrid (e : Env) (p : Nat → Pin) (z : Bits)
    (h : ∀ i, val e (p i) = z[i]?.getD false) (d k o : Nat) :
    (vec k (raw d)).get (z.drop o) =
      ((square p d k o).map (bits e),z.drop (o+k*d)) :=
  getGrid _ _ _ _ _ (fieldGrid e p z h d) _ _

theorem cubeGrid (e : Env) (n s k o : Nat) :
    (mats n s k).get (e.y.drop o) =
      ((cube (dim n s) k (count n s) o).map (List.map (bits e)),
        e.y.drop (o+count n s*(k*dim n s))) :=
  getGrid _ _ _ _ _ (rectGrid e Pin.y e.y (fun _ => rfl) (dim n s) k) _ _

theorem firstGrid (e : Env) (d : Nat) :
    (raw d).get e.y = (bits e (lane Pin.y d 0),e.y.drop d) := by
  simpa using fieldGrid e Pin.y e.y (fun _ => rfl) d 0

theorem addressGrid (e : Env) (n : Nat) (l : e.u.length ≥ n) :
    (address n).get e.u = (decodeNat (bits e (lane Pin.u n 0)),e.u.drop n) := by
  have f : bits e (lane Pin.u n 0) = e.u.take n := by
    apply List.ext_getElem
    · simp [lane,Nat.min_eq_left l]
    · intro i a b
      rw [List.getElem_take]
      have aux (k o j : Nat) (h : j < (grab Pin.u 1 o k).length) :
          (grab Pin.u 1 o k)[j] = Pin.u (o+j) := by
        induction k generalizing o j with
        | zero => contradiction
        | succ k ih =>
          cases j with
          | zero => rfl
          | succ j =>
            simp only [grab,List.getElem_cons_succ]
            rw [ih]; congr 1; omega
      simp only [bits,lane,List.getElem_map,aux,Nat.zero_add,val]
      have hi : i < e.u.length := by simp at b; omega
      simp [hi]
  rw [f]; rfl

def addrPins (n : Nat) := lane Pin.u n 0
def targetPins (n s : Nat) := lane Pin.u (dim n s) n
def rivalsPins (n s : Nat) := square Pin.u (dim n s) (count n s) (n+dim n s)
def panelPins (n s : Nat) := lane Pin.y (K n*size n s) 0
def matrixPins (n s k : Nat) := cube (dim n s) k (count n s) (K n*size n s)

theorem counterGrid (e : Env) (n s : Nat) (l : e.u.length ≥ n) :
    ((counter n s).get e.u).1 =
      (decodeNat (bits e (addrPins n)),bits e (targetPins n s),(rivalsPins n s).map (bits e)) := by
  simp only [counter,both,addressGrid e n l,fieldGrid e Pin.u e.u (fun _ => rfl),
    rectGrid e Pin.u e.u (fun _ => rfl)]
  rfl

theorem witnessGrid (e : Env) (n s k : Nat) :
    ((both (panel n s) (mats n s k)).get e.y).1 =
      (bits e (panelPins n s),(matrixPins n s k).map (List.map (bits e))) := by
  simp only [both,panel,firstGrid,cubeGrid]
  rfl

def normal : Query → Query
  | .build es (.below j) => .build es (.prefixQ j [])
  | q => q

theorem normalSpec (n s : Nat) (q : Query) :
    finiteTruth n s (normal q) = finiteTruth n s q := by
  cases q with
  | build es t => cases t with
    | below j => exact (rangeSpec n s es j).symm
    | prefixQ => rfl
  | _ => rfl

def matrix (n s : Nat) : Query → F
  | .live es => consistentF n s es (lane Pin.y (size n s) 0)
  | .build es (.below j) => judgeF n s es [] (panelPins n s) (matrixPins n s j)
      (addrPins n) (targetPins n s) (rivalsPins n s)
  | .build es (.prefixQ k p) => judgeF n s es p (panelPins n s) (matrixPins n s k)
      (addrPins n) (targetPins n s) (rivalsPins n s)
  | .finish h x p =>
    let z := lane Pin.y (size n s) 0
    A (A (prefixF p z) (validF n s z)) (E (parseF n s z (addrPins n) true) (readF n s (addrPins n) h x))

theorem matrixSpec (n s : Nat) (q : Query) (e : Env) (r : Bits)
    (lu : e.u.length = (question n s (normal q)).no) :
    run e r (matrix n s q) = (question n s (normal q)).test e.y e.u := by
  have len : (addrPins n).length = n := grabLength _ _ _ _
  have a : represents e n (addrPins n) (decodeNat (bits e (addrPins n))) := by
    simpa only [len] using reprDecode e (addrPins n)
  have panelEq (es : Errors) (k : Nat) (p : Bits)
      (l : e.u.length = (counter n s).cap) :
      run e r (judgeF n s es p (panelPins n s) (matrixPins n s k)
        (addrPins n) (targetPins n s) (rivalsPins n s)) =
      (question n s (.build es (.prefixQ k p))).test e.y e.u := by
    have le : e.u.length ≥ n := by simp only [counter,both,address] at l; omega
    rw [judgeSpec _ _ _ _ _ _ _ _ _ _ _ _ a]
    simp only [question,compile,counterGrid e n s le,witnessGrid]
  cases q with
  | live es => simp only [matrix,consistentSpec,normal,question,compile,firstGrid]
  | build es t => cases t <;> exact panelEq _ _ _ lu
  | finish h x p =>
    have le : e.u.length ≥ n := by exact Nat.le_of_eq lu.symm
    simp only [matrix,rA,rE,prefixSpec,validSpec,outputSpec _ _ _ _ _ _ _ a,readSpec _ _ _ _ _ _ _ len,
      normal,question,compile,firstGrid,addressGrid e n le]
    <;> rfl
end MCSP.Logic
