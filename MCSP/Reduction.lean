import MCSP.CircuitTruth
namespace MCSP.Logic
open Binary Streaming Growth

theorem validRecords (n s : Nat) (es : Errors) (h : (records n s).ok es) :
    validErrors n (3*size n s) es := ⟨h.1,fun p hp => (h.2 p hp).1⟩

theorem parsedCompact (n s : Nat) (z : Bits) :
    compact n s (3*size n s) (parseBody n s z) := by
  have nilOK : compact n s (3*size n s) (.live []) := ⟨Nat.zero_le _,by simp⟩
  cases z with
  | nil => exact nilOK
  | cons x z =>
    cases z with
    | nil => cases x <;> exact nilOK
    | cons y z =>
      cases x <;> cases y
      · exact validRecords _ _ _ ((records n s).sound z)
      · have h := (rangeFmt n s).sound z
        exact ⟨validRecords _ _ _ h.1,h.2⟩
      · have h := (prefixFmt n s).sound z
        exact ⟨validRecords _ _ _ h.1,h.2.1,h.2.2.1⟩
      · have h := (finalFmt n s).sound z
        let t := ((finalFmt n s).get z).1.1
        have ok : (pastFmt n s).ok t := h.1
        have his : validHistory n s (3*size n s) t := by
          refine ⟨⟨by simpa [errors] using ok.1,?_⟩,?_⟩
          · intro p hp
            obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
            exact (ok.2 v hv).1
          · exact fun v hv => (ok.2 v hv).2.2.1
        exact ⟨his,h.2.1.1,h.2.2.1⟩

def lower (z : Bits) :=
  let (n,s,q) := unpackQ z
  compiler n s q

def reduce (z : Bits) := serialize (lower z)

theorem reduceCorrect (z : Bits) : circuitTruth (reduce z) = Binary.accepts z := by
  unfold reduce lower Binary.accepts fixed
  cases unpackQ z with
  | mk n t =>
    rcases t with ⟨s,q⟩
    exact (compilerCorrect n s q).trans (blocksCorrect n s q).symm

theorem lowerLaw (z : Bits) :
    let (n,s,q) := unpackQ z
    (lower z).valid ∧ 2+(lower z).m+(lower z).n+(lower z).net.length ≤ netCap n s ∧
    (reduce z).length ≤ queryCap n s ∧ mass (matrix n s q) ≤ priceF (roof n s) := by
  let n := (unUnary z).1
  let s := (unUnary (unUnary z).2).1
  have h := parsedCompact n s (unUnary (unUnary z).2).2
  obtain ⟨a,b,c⟩ := compilerSize _ _ _ h
  exact ⟨a,b,c,matrixCost _ _ _ h⟩

theorem lowerPoly :
    ∃ d : Nat, ∀ z : Bits, circuitTruth (reduce z) = Binary.accepts z ∧ (lower z).valid ∧
      (reduce z).length + (lower z).net.length ≤ (z.length+2)^d := by
  obtain ⟨d,h⟩ := Growth.add queryPoly netPoly
  refine ⟨d,fun z => ?_⟩
  let n := (unUnary z).1
  let s := (unUnary (unUnary z).2).1
  have le : n+s ≤ z.length := by
    unfold n s
    have a := headerSize z
    have b := headerSize (unUnary z).2
    omega
  have sc : (lower z).valid ∧ 2+(lower z).m+(lower z).n+(lower z).net.length ≤ netCap n s ∧
      (reduce z).length ≤ queryCap n s :=
    ⟨(lowerLaw z).1,(lowerLaw z).2.1,(lowerLaw z).2.2.1⟩
  refine ⟨reduceCorrect _,sc.1,Nat.le_trans ?_ (Nat.le_trans (h n s)
    (Nat.pow_le_pow_left (by omega) _))⟩
  dsimp only; omega

theorem requestSpec (n s : Nat) (q : Query) (ok : compact n s (3*size n s) q) :
    reduce (encode n s q) = serialize (compiler n s q) ∧
    circuitTruth (serialize (compiler n s q)) = Binary.accepts (encode n s q) := by
  have eq : reduce (encode n s q) = serialize (compiler n s q) := by
    simp [reduce,lower,(encoding n s q ok).1]
  exact ⟨eq,by rw [← eq,reduceCorrect]⟩

#print axioms lowerPoly
end MCSP.Logic
