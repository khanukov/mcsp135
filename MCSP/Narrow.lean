import MCSP.Printer
namespace MCSP.Logic
open Emit

-- Keep a single out-of-bounds sentinel for each kind of input.
def clip (m n : Nat) : Pin → Pin
  | .c b => .c b
  | .y i => .y (min i m)
  | .u i => .u (min i n)

def narrow (m n d : Nat) : F → F
  | .pin p => .pin (clip m n p)
  | .reg i => .reg (min i d)
  | .gate o a b => .gate o (narrow m n d a) (narrow m n d b)
  | .bank xs f => .bank (xs.map (narrow m n d)) (narrow m n d f)

theorem narrowSize (m n d : Nat) (f : F) : mass (narrow m n d f) = mass f := by
  induction f using F.rec (motive_2 := fun xs =>
      volume (xs.map (narrow m n d)) = volume xs) with
  | pin | reg => simp [mass,narrow]
  | gate o a b ha hb => simp [mass,narrow,ha,hb]
  | bank xs f hx hf => rw [narrow,bankMass,bankMass,hx,hf]
  | nil => rfl
  | cons x xs hx hs =>
    simp only [volume,List.map_cons,List.sum_cons,hx] at hs ⊢
    rw [hs]

theorem clipId (m n : Nat) (p : Pin) : pinId m n (clip m n p) = pinId m n p := by
  cases p with
  | c => rfl
  | y i => by_cases h : i < m
           · simp [clip,Nat.min_eq_left (Nat.le_of_lt h),pinId]
           · simp [clip,Nat.min_eq_right (Nat.le_of_not_gt h),pinId,h]
  | u i => by_cases h : i < n
           · simp [clip,Nat.min_eq_left (Nat.le_of_lt h),pinId]
           · simp [clip,Nat.min_eq_right (Nat.le_of_not_gt h),pinId,h]

theorem narrowEmit (m n d : Nat) (f : F) :
    ∀ (r : List Nat) (b : Nat), r.length ≤ d → mass f ≤ d →
    emit m n r b (narrow m n d f) = emit m n r b f := by
  induction f using F.rec (motive_2 := fun xs =>
    ∀ (r : List Nat) (b : Nat), r.length ≤ d → volume xs ≤ d →
      emitRow m n r b (xs.map (narrow m n d)) = emitRow m n r b xs ∧
      (emitRow m n r b xs).2.length = xs.length) with
  | pin p => intros; simp [narrow,emit,clipId]
  | reg i =>
    intro r b h _
    by_cases t : i ≤ d
    · rw [narrow,Nat.min_eq_left t]
    simp only [narrow,emit,Nat.min_eq_right (show d ≤ i by omega),idx,
      List.getElem?_eq_none h,List.getElem?_eq_none (show r.length ≤ i by omega)]
  | gate o x y hx hy =>
    intro r b h l
    rw [mass] at l
    simp only [narrow,emit,hx r b h (by omega),hy r _ h (by omega)]
  | bank xs f hx hf =>
    intro r b h l
    rw [bankMass] at l
    obtain ⟨eq,len⟩ := hx r b h (by omega)
    have := volumeLower xs
    simp only [narrow,emit,eq]
    rw [hf _ _ (by omega) (by omega)]
  | nil => intros; exact ⟨rfl,rfl⟩
  | cons x xs hx hs =>
    rename_i r b h l
    have eq : volume (x::xs) = mass x + volume xs := by simp [volume]
    rw [eq] at l
    simp only [List.map_cons,emitRow,hx r b h (by omega),List.length_cons]
    exact ⟨by rw [(hs r _ h (by omega)).1], congrArg Nat.succ (hs r _ h (by omega)).2⟩

theorem narrowBuild (m n d : Nat) (f : F) (h : mass f ≤ d) :
    build m n (narrow m n d f) = build m n f := by
  unfold build
  rw [narrowEmit m n d f _ _ (Nat.zero_le _) h]
end MCSP.Logic
