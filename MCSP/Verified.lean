import MCSP.Serialize
namespace MCSP
open Streaming Binary Driver Growth

theorem headerSize (z : Bits) :
    (unUnary z).1 + (unUnary z).2.length ≤ z.length := by
  induction z with
  | nil => exact Nat.le_refl _
  | cons b z ih =>
    cases b
    · simp [unUnary]
    · simp only [unUnary,List.length_cons]
      omega

theorem rangeSize (n s : Nat) (es : Errors) (k : Nat) (le : k ≤ dim n s+1) :
    (question n s (.build es (.below k))).yes ≤ yMax n s ∧
    (question n s (.build es (.below k))).no ≤ uMax n s := by
  have ok : compact n s (3*size n s) (.build [] (.below k)) :=
    ⟨⟨Nat.zero_le _,by simp⟩,le⟩
  exact Binary.shape n s (.build [] (.below k)) ok

theorem decodeSize (n s : Nat) (b : Bits) :
    (question n s (parseBody n s b)).yes ≤ yMax n s ∧
    (question n s (parseBody n s b)).no ≤ uMax n s := by
  have a := Binary.shape n s (.live []) (show validErrors n (3*size n s) [] from ⟨Nat.zero_le _,by simp⟩)
  cases b with
  | nil => exact a
  | cons x b =>
    cases b with
    | nil => cases x <;> exact a
    | cons y b =>
      cases x <;> cases y
      · exact a
      · exact rangeSize n s _ _ ((rangeFmt n s).sound b).2
      · let k := ((prefixFmt n s).get b).1.2.1
        have h : k ≤ dim n s+2 := ((prefixFmt n s).sound b).2.1
        have ok : compact n s (3*size n s) (.build [] (.prefixQ k [])) :=
          ⟨⟨Nat.zero_le _,by simp⟩,h,Nat.zero_le _⟩
        exact Binary.shape n s (.build [] (.prefixQ k [])) ok
      · simp only [parseBody,question,compile,raw,vec,bit,Nat.mul_one,address,yMax,uMax]
        omega

theorem fixedWidths :
    ∃ d : Nat, ∀ z : Bits, (fixed z).yes + (fixed z).no ≤ (z.length+2)^d := by
  obtain ⟨d,h⟩ := polyEnvelope
  refine ⟨d,fun z => ?_⟩
  let n := (unUnary z).1
  let s := (unUnary (unUnary z).2).1
  have le : n+s ≤ z.length := by
    unfold n s
    have a := headerSize z
    have b := headerSize (unUnary z).2
    omega
  have sub : (fixed z).yes ≤ yMax n s ∧ (fixed z).no ≤ uMax n s :=
    decodeSize n s (unUnary (unUnary z).2).2
  refine Nat.le_trans ?_ (Nat.le_trans (h n s) (Nat.pow_le_pow_left (by omega) _))
  unfold envelope
  omega

def certificateRun (n s : Nat) (bs : Bits) :=
  (∀ t, within n s (trace n s bs t).1) ∧
  (trace n s bs (limit n s)).2.2 ≤ limitCalls n s ∧
  (trace n s bs (limit n s)).2.1 = [] ∧
  ∃ c, Driver.unpack n s (trace n s bs (limit n s)).1 = .halt c ∧
    match c with
    | some v => valid n s v = true ∧ ∀ j (hj : j < bs.length), parse n s v j = some bs[j]
    | none => ∀ v, ¬ (valid n s v = true ∧ ∀ j (hj : j < bs.length), parse n s v j = some bs[j])

theorem exactRun (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits) (len : bs.length = 2^n) :
    certificateRun n s bs := by
  obtain ⟨a,b,l,c,h,r⟩ := machineSpec n s hn hs bs len
  refine ⟨fun t => ⟨(a t).1,(a t).2.2⟩,b,l,c,h,?_⟩
  cases c <;> exact r

theorem verified :
    ∃ d : Nat, ∀ n s : Nat, 0 < n → n ≤ s → ∀ bs : Bits, bs.length = 2^n →
      envelope n s ≤ (n+s+2)^d ∧
      limit n s ≤ 5*(2^n + (n+s+2)^d) ∧
      certificateRun n s bs := by
  obtain ⟨d,h⟩ := polyEnvelope
  refine ⟨d,fun n s hn hs bs l => ⟨h n s,?_,exactRun _ _ hn hs bs l⟩⟩
  have p := h n s
  unfold envelope at p
  exact Nat.mul_le_mul_left 5 (Nat.add_le_add_left (by omega : limitCalls n s ≤ _) _)

theorem squareBound (r : Nat) (h : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r with
  | zero => omega
  | succ i ih =>
    by_cases hi : 4 ≤ i
    case neg =>
      have : i = 3 := by omega
      subst i
      decide
    specialize ih hi
    rw [Nat.pow_succ 2 i, Nat.pow_two, Nat.succ_mul, Nat.mul_succ]
    rw [Nat.pow_two] at ih
    have := Nat.mul_le_mul_right i hi
    omega

theorem verifiedSmall (m : Nat) :
    ∃ R, ∀ n r : Nat, R ≤ r → (r-1)^2 < n → n ≤ r^2 →
      ∀ bs : Bits, bs.length = 2^n →
        (envelope n (2^r))^m < 2^n ∧ certificateRun n (2^r) bs := by
  obtain ⟨R,t⟩ := subpower m
  refine ⟨R+4,fun n r l lo hi bs len => ?_⟩
  have v := Nat.le_trans hi (squareBound r (by omega))
  exact ⟨t n r (by omega) lo v,exactRun _ _ (by omega) v bs len⟩

def integrated (n s : Nat) (bs : Bits) :=
  ∃ t a z c, t ≤ 5*(2^n + envelope n s) ∧ a ≤ 2094*n*(size n s)^2 ∧
    Device.Run n s (.ready (startBits n s) bs) t a (.ready z []) ∧
    Driver.unpack n s z = .halt c ∧
    match c with
    | some v => valid n s v = true ∧ ∀ j (hj : j < bs.length), parse n s v j = some bs[j]
    | none => ∀ v, ¬ (valid n s v = true ∧ ∀ j (hj : j < bs.length), parse n s v j = some bs[j])

theorem integratedSpec (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits)
    (len : bs.length = 2^n) : integrated n s bs := by
  obtain ⟨t,a,z,c,l,b,p,f,e⟩ := Device.complete hn hs bs len
  refine ⟨t,a,z,c,by omega,b,p,f,?_⟩
  cases c <;> exact e

theorem endToEnd :
    ∃ d : Nat, ∀ n s : Nat, 0 < n → n ≤ s → ∀ bs : Bits, bs.length = 2^n →
      let g := Gates.gateBound n s (3*size n s)
      envelope n s + size n g ≤ (n+s+2)^d ∧ integrated n s bs ∧
      ∀ h x, validHistory n s (3*size n s) h →
        ∃ c : Bits, c.length = size n g ∧ valid n g c = true ∧
          ∀ j < 2^n, parse n g c j = some (Streaming.read n s h x j) := by
  obtain ⟨d,b⟩ := Growth.add polyEnvelope decoderLength
  exact ⟨d,fun n s hn hs bs len =>
    ⟨b n s,integratedSpec _ _ hn hs bs len,Gates.encodedDecoder _ _⟩⟩

theorem endToEndSmall (m : Nat) :
    ∃ R, ∀ n r : Nat, R ≤ r → (r-1)^2 < n → n ≤ r^2 →
      ∀ bs : Bits, bs.length = 2^n →
        (envelope n (2^r))^m < 2^n ∧ integrated n (2^r) bs := by
  obtain ⟨R,t⟩ := subpower m
  refine ⟨R+4,fun n r l lo hi bs len => ?_⟩
  have v := Nat.le_trans hi (squareBound r (by omega))
  exact ⟨t n r (by omega) lo v,integratedSpec _ _ (by omega) v bs len⟩

#print axioms endToEnd
#print axioms endToEndSmall
#print axioms verified
#print axioms verifiedSmall
#print axioms fixedWidths
end MCSP
