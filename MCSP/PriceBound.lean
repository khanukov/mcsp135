import MCSP.Budget

namespace MCSP.Logic
open Streaming Binary Growth

def roof (n s : Nat) :=
  n+2+s+3*size n s+(K n+1)+K n*size n s+tDim n (size n s)+(dim n s+2)+count n s

theorem room (n s : Nat) : Room n s (roof n s) := by
  constructor <;> unfold roof <;> omega

def judgeP (b : Nat) := 4*b + b*(consistentP b+1)+badP b+rivalsP b+8
def priceF (b : Nat) := judgeP b + consistentP b + 4*b + 3*parseP b + readP b + 10

theorem rectPins (p : Nat → Pin) (d k o b : Nat) (u : d ≤ b) (v : k ≤ b) :
    rect b (square p d k o) := by
  refine ⟨by simpa [square],?_⟩
  intro x h
  obtain ⟨j,rfl⟩ := fromGrab _ _ _ _ _ h
  simpa [lane]

theorem costJudge {n s b : Nat} (v : Room n s b) (es : Errors) (k : Nat) (p : Bits)
    (l : es.length ≤ b) (a : k ≤ b) (t : p.length ≤ b) :
    mass (judgeF n s es p (panelPins n s) (matrixPins n s k)
      (addrPins n) (targetPins n s) (rivalsPins n s)) ≤ judgeP b := by
  have h := v.hashes
  have d := v.target
  have m := v.code
  have small : (addrPins n).length ≤ b := by simp [addrPins,lane]; have := v.base; omega
  have e : ∀ y, mass (badF n s es (panelPins n s) (addrPins n) y) ≤ badP b :=
    fun y => badCost v _ _ _ _ small l
  have r := rivalCost _ (matrixPins n s k) (rivalsPins n s) (targetPins n s) e
    (by simpa [matrixPins,cube]) (by
      intro q hq
      obtain ⟨o,rfl⟩ := fromGrab _ _ _ _ _ hq
      exact rectPins _ _ _ _ _ (by omega) a)
    (rectPins _ _ _ _ _ (by omega) h)
  have q := e (targetPins n s)
  have f := prefixCost p (panelPins n s)
  obtain ⟨len,g⟩ := piecesBound (size n s) (K n) (panelPins n s)
  have u := allCost _ (consistentF n s es) b (consistentP b)
    (show (pieces (size n s) (panelPins n s) (K n)).length ≤ b by have := v.panel; omega)
    (fun x hx => consistentCost v _ x (Nat.le_trans (g x hx) (by omega)) l)
  simp only [judgeP,judgeF,A,N,X,C,mass]
  omega

theorem matrixCost (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    mass (matrix n s q) ≤ priceF (roof n s) := by
  have v := room n s
  have a := v.base
  have c := v.code
  have d := v.target
  have p := v.slots
  have len : (lane Pin.y (size n s) 0).length ≤ roof n s := by simp [lane]; omega
  unfold priceF
  cases q with
  | live es =>
    have l := h.1
    rw [matrix]; have := consistentCost v es _ len (by omega); omega
  | build es t =>
    have l := h.1.1
    cases t with
    | below j =>
      have u : j ≤ dim n s+1 := h.2
      rw [matrix]
      have := costJudge v es j [] (by omega) (by omega) (Nat.zero_le _)
      omega
    | prefixQ k z =>
      have u := h.2.1
      have w := h.2.2
      rw [matrix]
      have := costJudge v es k z (by omega) (by omega) (by omega)
      omega
  | finish t x z =>
    have l : t.length ≤ 3 * size n s := by simpa [errors] using h.1.1.1
    have u := h.2.2
    have le : (addrPins n).length ≤ roof n s := by simp [addrPins,lane]; omega
    have f := prefixCost z (lane Pin.y (size n s) 0)
    have g := validCost v _ len
    have r := parseCost v _ _ true len le
    have q := readCost v _ t x le (by omega)
    simp only [matrix,A,E,mass]; omega

theorem roofPoly : Poly roof := by
  have copies : Poly (fun n s => tDim n (size n s)) :=
    mul (const 32) (add (add left lengthPoly) (const 1))
  exact add (add (add (add (add (add (add (add left (const 2)) right)
    (mul (const 3) lengthPoly)) (add kPoly (const 1))) (mul kPoly lengthPoly))
      copies) (add dPoly (const 2))) hPoly

theorem pricePoly : Poly (fun n s => priceF (roof n s)) := by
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
  have c : Poly (fun n s => consistentP (roof n s)) :=
    add (add (mul (const 2) x) (mul b (add (add x (const 2)) (const 1)))) (const 3)
  have y : Poly (fun n s => panelP (roof n s)) :=
    add (add (mul b (add (mul b (add x (const 4))) (const 1))) b) (const 2)
  have r : Poly (fun n s => readP (roof n s)) :=
    add (mul b (add (add (add (mul (const 2) (add (mul b (add four (const 9))) (const 1)))
      (mul (const 8) b)) y) (const 20))) y
  have bad : Poly (fun n s => badP (roof n s)) :=
    add (mul b (add (add (add c x) y) (const 3))) (const 1)
  have col : Poly (fun n s => collideP (roof n s)) :=
    add (mul b (add (add (mul (const 8) b) (const 3)) (const 1))) (const 1)
  have rv : Poly (fun n s => rivalsP (roof n s)) :=
    add (mul b (add (add (add bad four) col) (const 7))) (const 1)
  have j : Poly (fun n s => judgeP (roof n s)) :=
    add (add (add (add four (mul b (add c (const 1)))) bad) rv) (const 8)
  exact add (add (add (add (add j c) four) (mul (const 3) x)) r) (const 10)
end MCSP.Logic
