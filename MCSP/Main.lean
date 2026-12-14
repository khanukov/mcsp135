import MCSP.Prediction
namespace MCSP
open Streaming Binary Logic CircuitMachine Growth Driver

def resources (n s : Nat) :=
  envelope n s + priceF (roof n s) + netCap n s + queryCap n s +
  limitCalls n s * queryCap n s + emitCap n s + printCap n s +
  overhead n s + Predictor.cap n s + Predictor.lengthBound (Predictor.cap n s) +
  (5+overhead n s)*Predictor.delay n s

theorem resourcesPoly : Poly resources := by
  have e : Poly emitCap := mul (add pricePoly (const 6)) pricePoly
  have p : Poly printCap := add (add queryPoly (mul (const 4) netPoly)) (const 5)
  have c : Poly CircuitMachine.cost := add (add (add e p) (mul (const 2) queryPoly)) (const 4)
  have t : Poly overhead := mul (add (const 5) c) callsPoly
  exact add (add (add (add (add (add (add (add (add (add polyEnvelope pricePoly) netPoly)
    queryPoly) (mul callsPoly queryPoly)) e) p) t) Predictor.capPoly) Predictor.lengthPoly)
    (mul (add (const 5) t) Predictor.delayPoly)

def provedSearch (n s : Nat) (bs : Bits) :=
  ∃ t a z c, t ≤ 2^n * resources n s ∧ a ≤ 2094*n*(size n s)^2 ∧
    Timed.Path n s (.main (.ready (startBits n s) bs)) t a (.main (.ready z [])) ∧
    Driver.unpack n s z = .halt c ∧
    match c with
    | some v => valid n s v = true ∧ ∀ j (hj : j < bs.length), parse n s v j = some bs[j]
    | none => ∀ v, ¬ (valid n s v = true ∧ ∀ j (hj : j < bs.length), parse n s v j = some bs[j])

theorem searchCorrect (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits)
    (len : bs.length = 2^n) : provedSearch n s bs := by
  obtain ⟨t,a,z,c,b,k,g,u,r⟩ := CircuitMachine.complete hn hs bs len
  obtain ⟨j,d,path⟩ := Timed.simulate g
  refine ⟨j,a,z,c,?_,k,path,u,?_⟩
  · have lo : 1 ≤ 2^n := Nat.pow_pos (by decide)
    have le := Nat.mul_le_mul_right (overhead n s) lo
    have e : t ≤ 2^n*(5+overhead n s) := by rw [Nat.mul_add]; omega
    have l : (5+overhead n s)*Predictor.delay n s ≤ resources n s := by
      unfold resources; omega
    refine Nat.le_trans d (Nat.le_trans (Nat.mul_le_mul_right _ e) ?_)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ l
  · cases c <;> exact r

theorem compiledSearch :
    ∃ d : Nat, ∀ n s : Nat, 0 < n → n ≤ s → ∀ bs : Bits, bs.length = 2^n →
      resources n s ≤ (n+s+2)^d ∧ provedSearch n s bs := by
  obtain ⟨d,h⟩ := resourcesPoly
  exact ⟨d,fun n s hn hs bs len => ⟨h n s,searchCorrect n s hn hs bs len⟩⟩

theorem compiledSmall (m : Nat) :
    ∃ R, ∀ n r : Nat, R ≤ r → (r-1)^2 < n → n ≤ r^2 →
      ∀ bs : Bits, bs.length = 2^n →
        (resources n (2^r))^m < 2^n ∧ provedSearch n (2^r) bs := by
  obtain ⟨R,h⟩ := subpowerOf resourcesPoly m
  refine ⟨R+4,fun n r l lo hi bs len => ?_⟩
  have v := Nat.le_trans hi (squareBound r (by omega))
  exact ⟨h n r (by omega) lo v,searchCorrect _ _ (by omega) v bs len⟩

-- An individual compiled predicate has a finite-control tape verifier.
theorem gateVerifier (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    let c := compiler n s q
    finiteTruth n s q = true ↔
      ∃ y : Bits, y.length = c.m ∧ ∀ u : Bits, u.length = c.n →
        Tape.evaluate c y u (netCap n s) = true := by
  let c := compiler n s q
  obtain ⟨v,l,_⟩ := compilerSize _ _ _ h
  have eq : finiteTruth n s q = true ↔
      ∃ y : Bits, y.length = c.m ∧ ∀ u : Bits, u.length = c.n → c.eval y u = true := by
    rw [← truthSpec]
    simp [c,answerBlock,Logic.Circuit.block,List.any_eq_true,List.all_eq_true,wordMem]
  rw [eq]
  constructor
  · rintro ⟨y,b,t⟩
    exact ⟨y,b,fun u a => (Tape.circuitRun c y u _ v b a l).1.trans (t u a)⟩
  · rintro ⟨y,b,t⟩
    exact ⟨y,b,fun u a => (Tape.circuitRun c y u _ v b a l).1.symm.trans (t u a)⟩

#print axioms compiledSearch
#print axioms compiledSmall
#print axioms gateVerifier
end MCSP
