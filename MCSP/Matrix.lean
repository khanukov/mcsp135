import MCSP.Threshold
namespace MCSP.Logic
open Binary Streaming

def prefixF : Bits → Bus → F
  | [],_ => C true
  | _::_,[] => C false
  | b::bs,x::xs => A (E (C b) (.pin x)) (prefixF bs xs)

theorem prefixSpec (e : Env) (r p : Bits) (z : Bus) :
    run e r (prefixF p z) = p.isPrefixOf (bits e z) := by
  induction p generalizing z with
  | nil => simp [prefixF]
  | cons b bs ih =>
    cases z with
    | nil => simp [prefixF,bits]
    | cons x xs =>
      rw [prefixF,rA,rE,rC,run,ih]
      exact (List.isPrefixOf_cons₂).symm

def same : Bus → Bus → F
  | [],[] => C true
  | x::xs,y::ys => A (E (.pin x) (.pin y)) (same xs ys)
  | _,_ => C false

theorem sameSpec (e : Env) (r : Bits) (x y : Bus) :
    run e r (same x y) = (bits e x == bits e y) := by
  apply Bool.eq_iff_iff.mpr
  induction x generalizing y with
  | nil => cases y <;> simp [same,bits]
  | cons p ps ih =>
    cases y with
    | nil => simp [same,bits]
    | cons q qs =>
      rw [same,rA,Bool.and_eq_true,rE,ih,run,run,beq_iff_eq,beq_iff_eq,beq_iff_eq]; simp [bits]

def dotF : Bus → Bus → F
  | x::xs,y::ys => X (A (.pin x) (.pin y)) (dotF xs ys)
  | _,_ => C false

theorem dotSpec (e : Env) (r : Bits) (x y : Bus) :
    run e r (dotF x y) = dot (bits e x) (bits e y) := by
  induction x generalizing y with
  | nil => cases y <;> simp [dotF,bits,dot]
  | cons p ps ih =>
    cases y with
    | nil => simp [dotF,bits,dot]
    | cons q qs =>
      rw [dotF,rX,rA,run,run,ih]; rfl

def collide (m : List Bus) (x y : Bus) :=
  allF m (fun a => E (dotF a x) (dotF a y))

theorem collideSpec (e : Env) (r : Bits) (m : List Bus) (x y : Bus) :
    run e r (collide m x y) = hits (m.map (bits e)) (bits e x,bits e y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [collide,runAll,List.all_eq_true,rE,dotSpec,beq_iff_eq,hits,image,List.map_map]
  exact List.map_inj_left.symm

def powerF (l : Nat) (good : Bus → F) (x : Bus) : Nat → F
  | 0 => C x.isEmpty
  | k+1 => A (good (x.take l)) (powerF l good (x.drop l) k)

def badF (n s : Nat) (es : Errors) (z addr x : Bus) :=
  powerF (size n s) (fun c => A (consistentF n s es c)
    (X (parseF n s c addr true) (panelF n s z addr))) x (tDim n (size n s))

theorem badSpec (e : Env) (r : Bits) (n s : Nat) (es : Errors) (z addr x : Bus) (i : Nat)
    (h : represents e n addr i) :
    run e r (badF n s es z addr x) = testBad n s es (bits e z) i (bits e x) := by
  unfold badF testBad
  generalize tDim n (size n s) = k
  induction k generalizing x with
  | zero => cases x <;> simp [powerF,checkPower,bits]
  | succ k ih =>
    rw [powerF,checkPower,rA,rA,consistentSpec,rX,outputSpec _ _ _ _ _ _ i h,
      panelSpec _ _ _ _ _ _ i h,ih,bitsTake,bitsDrop]

def rivalsF (p : Bus → F) : List (List Bus) → List Bus → Bus → F
  | [],[],_ => C true
  | m::ms,y::ys,x =>
    A (A (A (p y) (N (same y x))) (collide m x y)) (rivalsF p ms ys x)
  | _,_,_ => C false

theorem rivalsSpec (e : Env) (r : Bits) (n s : Nat) (es : Errors) (z addr x : Bus)
    (ms : List (List Bus)) (ys : List Bus) (i : Nat) (h : represents e n addr i) :
    run e r (rivalsF (badF n s es z addr) ms ys x) =
      challenge (testBad n s es (bits e z) i) (ms.map (List.map (bits e))) (ys.map (bits e)) (bits e x) := by
  induction ms generalizing ys with
  | nil => cases ys <;> simp [rivalsF,challenge]
  | cons m ms ih =>
    cases ys with
    | nil => simp [rivalsF,challenge]
    | cons y ys =>
      simp only [rivalsF,rA,rN,sameSpec,collideSpec,badSpec _ _ _ _ _ _ _ _ i h,
        ih,List.map_cons,challenge,bne]

def judgeF (n s : Nat) (es : Errors) (p : Bits) (z : Bus) (ms : List (List Bus))
    (a x : Bus) (ys : List Bus) :=
  let bad := badF n s es z a
  A (A (prefixF p z) (allF (pieces (size n s) z (K n)) (consistentF n s es)))
    (N (A (bad x) (rivalsF bad ms ys x)))

theorem judgeSpec (e : Env) (r : Bits) (n s : Nat) (es : Errors) (p : Bits) (z : Bus)
    (ms : List (List Bus)) (a x : Bus) (ys : List Bus) (i : Nat) (h : represents e n a i) :
    run e r (judgeF n s es p z ms a x ys) =
    judge n s es p (bits e z) (ms.map (List.map (bits e))) (i,bits e x,ys.map (bits e)) := by
  simp only [judgeF,rA,rN,runAll,prefixSpec,consistentSpec,badSpec _ _ _ _ _ _ _ _ i h,
    rivalsSpec _ _ _ _ _ _ _ _ _ _ i h,judge,matrixTest,← piecesSpec e _ z,List.all_map]
  rfl
end MCSP.Logic
