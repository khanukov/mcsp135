import MCSP.Memory
namespace MCSP.Growth
open Streaming Binary Driver

def Poly (f : Nat → Nat → Nat) := ∃ d : Nat, ∀ n s, f n s ≤ (n+s+2)^d

theorem left : Poly (fun n _ => n) := ⟨1,by intros; dsimp only; rw [Nat.pow_one]; omega⟩
theorem right : Poly (fun _ s => s) := ⟨1,by intros; dsimp only; rw [Nat.pow_one]; omega⟩

theorem const (a : Nat) : Poly (fun _ _ => a) :=
  ⟨a,fun _ _ => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) _)⟩

theorem add {f g : Nat → Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun n s => f n s + g n s) := by
  obtain ⟨i,l⟩ := a
  obtain ⟨j,r⟩ := b
  refine ⟨i+j+1,fun n s => ?_⟩
  have u := Nat.le_trans (l n s) (Nat.pow_le_pow_right (by omega) (show i ≤ i+j by omega))
  have v := Nat.le_trans (r n s) (Nat.pow_le_pow_right (by omega) (show j ≤ i+j by omega))
  dsimp only
  rw [Nat.pow_succ]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_left _ (show 2 ≤ n+s+2 by omega))

theorem mul {f g : Nat → Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun n s => f n s * g n s) := by
  obtain ⟨i,l⟩ := a
  obtain ⟨j,r⟩ := b
  exact ⟨i+j,fun n s => by rw [Nat.pow_add]; exact Nat.mul_le_mul (l _ _) (r _ _)⟩

theorem log {f : Nat → Nat → Nat} (a : Poly f) : Poly (fun n s => (f n s).log2) := by
  obtain ⟨i,l⟩ := a
  exact ⟨i,fun n s => Nat.le_trans (Nat.log2_le_self _) (l n s)⟩

theorem lengthPoly : Poly size := by
  have w : Poly width := add (log (add (add left right) (const 1))) (const 1)
  exact add (mul (const 2) w) (mul right (add (const 2) (mul (const 2) w)))

theorem kPoly : Poly (fun n _ => K n) := add (mul (const 256) (add left (const 1))) (const 1)
theorem dPoly : Poly dim :=
  mul (mul (const 32) (add (add left lengthPoly) (const 1))) lengthPoly
theorem hPoly : Poly count := add (add left dPoly) (const 2)
theorem roundsPoly : Poly rounds := add (log (add dPoly (const 1))) (const 1)
theorem callsPoly : Poly limitCalls := by
  change Poly (fun n s => 2094*n*(size n s)^2)
  simp only [Nat.pow_two]
  exact mul (mul (const 2094) left) (mul lengthPoly lengthPoly)

def envelope (n s : Nat) :=
  limitCalls n s + boundQ n s + yMax n s + uMax n s + Driver.capacity n s +
    storage n s + ticksMax n s + Gates.gateBound n s (3*size n s) +
    limitCalls n s * boundQ n s


theorem rawPoly {f : Nat → Nat → Nat} (a : Poly f) :
    Poly (fun n s => (raw (f n s)).cap) := mul a (const 1)
theorem smallPoly {f : Nat → Nat → Nat} (a : Poly f) :
    Poly (fun n s => (small (f n s)).cap) := add a (const 1)
theorem varPoly {f g : Nat → Nat → Nat} (a : Poly f) (b : Poly g) :
    Poly (fun n s => f n s + 1 + f n s*g n s) := add (add a (const 1)) (mul a b)

theorem pan : Poly (fun n s => (panel n s).cap) := rawPoly (mul kPoly lengthPoly)
theorem prev : Poly (fun n s => (pastFmt n s).cap) :=
  varPoly (mul (const 3) lengthPoly) (add left (add (const 1) pan))
theorem recP : Poly (fun n s => (records n s).cap) :=
  varPoly (mul (const 3) lengthPoly) (add left (const 1))
theorem lastP : Poly (fun n s => (finalFmt n s).cap) :=
  add prev (add pan (varPoly lengthPoly (const 1)))
theorem fieldPoly : Poly boundQ :=
  add (add (add (add left (const 1)) (add right (const 1))) (const 2))
    (add (add (add recP (add recP (smallPoly (add dPoly (const 1)))))
      (add recP (add (smallPoly (add dPoly (const 2))) (varPoly (mul kPoly lengthPoly) (const 1)))))
      lastP)

theorem storagePoly : Poly storage :=
  add (add (add left (const 1)) (add prev pan)) (const 1)

theorem memPoly : Poly Driver.capacity := by
  have b : Poly (fun n s => (base n s).cap) := add (add left (const 1)) prev
  have r : Poly (fun n s => (rangeData n s).cap) := add b
    (add (smallPoly (add dPoly (const 2)))
    (add (smallPoly (add dPoly (const 1))) (smallPoly roundsPoly)))
  have f : Poly (fun n s => (fillData n s).cap) := add b
    (add (smallPoly (add dPoly (const 2))) (add (varPoly (mul kPoly lengthPoly) (const 1))
      (smallPoly (mul kPoly lengthPoly))))
  exact add (add (add (add (add (add (add (const 8) storagePoly) b) r) f)
    (add prev pan)) (add lastP (smallPoly lengthPoly))) lengthPoly

theorem polyEnvelope : Poly envelope := by
  have yes : Poly yMax := add (add (add lengthPoly (add dPoly (const 3)))
    (mul kPoly lengthPoly)) (mul hPoly (mul (add dPoly (const 2)) dPoly))
  have no : Poly uMax := add (add (add (const 1) left) dPoly) (mul hPoly dPoly)
  have v : Poly Gates.panelPrice := add (mul kPoly right) (mul (mul (const 2) kPoly) kPoly)
  have gates : Poly (fun n s => Gates.gateBound n s (3*size n s)) :=
    add v (mul (mul (const 3) lengthPoly) (add (add v (mul (const 4) left)) (const 8)))
  have traffic : Poly ticksMax := mul (add (mul (const 2) fieldPoly) (const 3)) callsPoly
  exact add (add (add (add (add (add (add (add callsPoly fieldPoly) yes) no)
    memPoly) storagePoly) traffic) gates) (mul callsPoly fieldPoly)

theorem subpowerOf {f : Nat → Nat → Nat} (poly : Poly f) (m : Nat) : ∃ R, ∀ n r : Nat, R ≤ r → (r-1)^2 < n → n ≤ 2^r →
    (f n (2^r))^m < 2^n := by
  obtain ⟨d,h⟩ := poly
  refine ⟨4*(d*m)+3,fun n r large lo hi => ?_⟩
  have baseLe : n + 2^r + 2 ≤ 2^(2*r) := by
    have e : 2 ≤ 2^r := Nat.le_trans (by decide : 2 ≤ 2^2)
      (Nat.pow_le_pow_right (by decide) (by omega))
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide) (show r+2 ≤ 2*r by omega))
    rw [Nat.pow_add]; omega
  have e : (2*r)*(d*m) < n := by
    have a := Nat.mul_le_mul (show r ≤ 2*(r-1) by omega)
      (show 4*(d*m) ≤ r-1 by omega)
    rw [Nat.mul_left_comm, Nat.mul_assoc 2,← Nat.pow_two] at a
    rw [Nat.mul_assoc]
    omega
  refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_left
    (Nat.le_trans (h n (2^r)) (Nat.pow_le_pow_left baseLe d)) m) ?_
  rw [← Nat.pow_mul,← Nat.pow_mul]
  exact Nat.pow_lt_pow_of_lt (by decide) e

theorem subpower (m : Nat) : ∃ R, ∀ n r : Nat, R ≤ r → (r-1)^2 < n → n ≤ 2^r →
    (envelope n (2^r))^m < 2^n := subpowerOf polyEnvelope m

#print axioms subpower
end MCSP.Growth
