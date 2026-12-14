import MCSP.Finite
namespace MCSP.Streaming
open Program

theorem logBudget (n L : Nat) (hn : n ≤ L) :
    (tDim n L*L+1).log2 + 1 ≤ 7 + L + L := by
  have p : L < 2^L := Nat.lt_two_pow_self
  have h : 32*(n+L+1)*L + 1 < 2^(7+L+L) := by
    have le := Nat.mul_le_mul (show 32*(n+L+1) ≤ 64*2^L by omega) (Nat.le_of_lt p)
    rw [Nat.pow_add,Nat.pow_add]
    have eq : 2^7 = 128 := by decide
    rw [eq,Nat.mul_assoc 128]
    rw [Nat.mul_assoc 64] at le
    have z : 0 < 2^L*2^L := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  exact (Nat.log2_lt (by omega : tDim n L*L+1 ≠ 0)).mpr h

theorem priceBound (n s : Nat) (p : 0 < n) (le : n ≤ s) :
    price n s ≤ 523 * n * size n s := by
  have h : n ≤ size n s := by
    have e := Nat.mul_le_mul_left s (show 1 ≤ 2+2*width n s by omega)
    rw [Nat.mul_one] at e
    unfold size; omega
  have l := logBudget n _ h
  have a := Nat.mul_le_mul_right (size n s) p
  change 1 * size n s ≤ _ at a
  rw [Nat.one_mul] at a
  unfold price rounds K
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 256,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 523]
  omega

theorem queryBound (n s : Nat) (p : 0 < n) (le : n ≤ s) :
    (3*size n s+1)*price n s + (size n s+1) ≤ 2094 * n * (size n s)^2 := by
  let L := size n s
  have pos : 0 < L := by unfold L size width; omega
  have e := Nat.mul_le_mul (show 3*L+1 ≤ 4*L by omega) (priceBound n s p le)
  have eq : 4*L*(523*n*L) = 2092*n*L^2 := by
    rw [Nat.pow_two]
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm L 523,Nat.mul_left_comm L n]
    simp only [← Nat.mul_assoc]
  change (3*L+1)*price n s + (L+1) ≤ 2094*n*L^2
  change (3*L+1)*price n s ≤ 4*L*(523*n*L) at e
  rw [eq,Nat.mul_assoc 2092] at e
  rw [Nat.mul_assoc 2094]
  have a := Nat.mul_le_mul_left L (show 1 ≤ L from pos)
  rw [Nat.mul_one,← Nat.pow_two] at a
  have b := Nat.mul_le_mul_right (L^2) (show 1 ≤ n from p)
  rw [Nat.one_mul] at b
  omega

theorem boundedMCSP (n s : Nat) (p : 0 < n) (le : n ≤ s)
    (bs : Bits) (length : bs.length = 2^n) :
    calls (finiteTruth n s) (algorithm n s bs) ≤ 2094*n*(size n s)^2 ∧
    result (solves n s bs) (runQ (finiteTruth n s) (algorithm n s bs)) := by
  obtain ⟨c,r⟩ := verifiedQueries n s bs length
  exact ⟨Nat.le_trans c (queryBound _ _ p le),r⟩

#print axioms boundedMCSP

def safe {Q A : Type} (o : Q → Bool) (ok : Q → Prop) : Program Q A → Prop
  | .done _ => True
  | .ask q f => ok q ∧ safe o ok (f (o q))

theorem safeChain {Q A B : Type} (o : Q → Bool) (ok : Q → Prop) (p : Program Q A)
    (f : A → Program Q B) (a : safe o ok p) (b : safe o ok (f (runQ o p))) :
    safe o ok (chain p f) := by
  induction p with
  | done => exact b
  | ask q g ih => exact ⟨a.1,ih (o q) a.2 b⟩

theorem safeRecover {Q : Type} (o : Q → Bool) (ok : Q → Prop) (query : Bits → Q)
    (p : Bits) (k : Nat) (e : ∀ z : Bits, z.length ≤ p.length+k → ok (query z)) :
    safe o ok (recover query p k) := by
  induction k generalizing p with
  | zero => trivial
  | succ k ih =>
    rw [recover,safe]
    refine ⟨e _ (by simp),ih _ ?_⟩
    intro z h
    apply e
    simp at h; omega

def shapeQ (n s : Nat) : Instance.Query → Prop
  | .below j => j ≤ dim n s+1
  | .prefixQ k p => k ≤ dim n s+2 ∧ p.length ≤ K n*size n s

theorem safeBisect (n s : Nat) (o : Instance.Query → Bool) (l h r : Nat)
    (bound : h ≤ dim n s+1) (order : l ≤ h+1) :
    safe o (shapeQ n s) (bisect Instance.Query.below l h r) ∧
    runQ o (bisect Instance.Query.below l h r) ≤ dim n s+2 := by
  induction r generalizing l h with
  | zero => exact ⟨trivial,by rw [bisect,runQ]; omega⟩
  | succ r ih =>
    simp only [bisect,safe,runQ]
    refine ⟨⟨by unfold shapeQ; omega,?_⟩,?_⟩
    · split
      · exact (ih _ _ (by omega) (by omega)).1
      · exact (ih _ _ bound (by omega)).1
    · split
      · exact (ih _ _ (by omega) (by omega)).2
      · exact (ih _ _ bound (by omega)).2

def validErrors (n B : Nat) (es : Errors) := es.length ≤ B ∧ ∀ e ∈ es, e.1 < 2^n
def validHistory (n s B : Nat) (h : History) :=
  validErrors n B (errors h) ∧ ∀ t ∈ h, t.2.2.length = K n*size n s

def compact (n s B : Nat) : Query → Prop
  | .live es => validErrors n B es
  | .build es q => validErrors n B es ∧ shapeQ n s q
  | .finish h x p => validHistory n s B h ∧ x.length = K n*size n s ∧ p.length ≤ size n s

theorem liftSafe (n s B : Nat) (es : Errors) (v : validErrors n B es)
    (p : Program Instance.Query Bits) (a : safe (inst n s es).truth (shapeQ n s) p) :
    safe (truth n s) (compact n s B) (liftQ es p) := by
  induction p with
  | done => trivial
  | ask q f ih =>
    have eq : truth n s (.build es q) = (inst n s es).truth q := by
      apply Bool.eq_iff_iff.mpr
      rw [truthIff,Instance.truthIff]; rfl
    rw [liftQ,safe,eq]
    exact ⟨⟨v,a.1⟩,ih _ a.2⟩

theorem safeBuild (n s B : Nat) (es : Errors) (v : validErrors n B es)
    (pos : 0 < (space n s es).length) :
    safe (truth n s) (compact n s B) (buildQ n s es) ∧
    (runQ (truth n s) (buildQ n s es)).length = K n*size n s := by
  have w := sub n s es
  have len := w.length_le
  rw [wordCount] at len
  let I := inst n s es
  obtain ⟨_,k,hk,got,_⟩ := I.programSpec
    (fun c hc => (wordMem _ _).mp (w.subset hc)) (List.Nodup.sublist w (wordsND _))
    len pos (rounds n s) Nat.lt_log2_self
  rw [buildQ,(liftSpec _ _ _ _).1]
  refine ⟨liftSafe n s B es v _ ?_,got.1⟩
  unfold Instance.program
  apply safeChain
  · exact (safeBisect n s I.truth 0 I.limit _ (Nat.le_refl _) (Nat.zero_le _)).1
  · apply safeRecover
    intro z hz
    refine ⟨?_,by simpa using hz⟩
    exact (safeBisect n s I.truth 0 I.limit _ (Nat.le_refl _) (Nat.zero_le _)).2

theorem safeStream (n s B : Nat) (bs : Bits) (i k : Nat) (h : History) (x : Bits)
    (len : i+bs.length = 2^n) (vh : validHistory n s B h) (room : h.length + k ≤ B)
    (vx : x.length = K n*size n s)
    (g : good n s (errors h) x) (pos : 0 < (space n s (errors h)).length)
    (budget : 3^k * (space n s (errors h)).length < 4^k) :
    safe (truth n s) (compact n s B) (stream n s i h x bs) := by
  induction bs generalizing i k h x with
  | nil =>
    rw [stream,finish,safe]
    refine ⟨⟨vh,vx,Nat.zero_le _⟩,?_⟩
    split
    · apply safeChain
      · apply safeRecover
        exact fun z hz => ⟨vh,vx,by simpa using hz⟩
      · trivial
    · trivial
  | cons b bs ih =>
    rw [List.length_cons] at len
    have next : i+1+bs.length = 2^n := by omega
    rw [stream]
    split
    · exact ih _ _ _ _ next vh room vx g pos budget
    · rename_i wrong
      cases k with
      | zero => rw [Nat.pow_zero,Nat.one_mul] at budget; omega
      | succ k =>
        let hs : History := (i,b,x)::h
        have v : validHistory n s B hs := by
          refine ⟨⟨by simp [errors,hs]; omega,?_⟩,?_⟩
          · intro e he
            rcases List.mem_cons.mp he with u|u
            · subst e; simp; omega
            · exact vh.1.2 e u
          · intro t ht
            rcases List.mem_cons.mp ht with u|u
            · subst t; exact vx
            · exact vh.2 t u
        have lower : 3^k*(space n s (errors hs)).length < 4^k := by
          have le := Nat.mul_le_mul_left (3^k) (g i (by omega) b wrong)
          change 3^k * (4 * (space n s (errors hs)).length) ≤ _ at le
          rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (4^k)] at budget
          rw [← Nat.mul_assoc,Nat.mul_comm (3^k) 4,Nat.mul_assoc] at le
          omega
        rw [restart,safe]
        refine ⟨v.1,?_⟩
        split
        · rename_i alive
          have p : 0 < (space n s (errors hs)).length := (truthIff _ _ _).mp alive
          obtain ⟨ok,l⟩ := safeBuild n s B (errors hs) v.1 p
          exact safeChain _ _ _ _ ok (ih _ _ hs _ next v (by simp [hs]; omega)
            l (phase _ _ _ p).2 p lower)
        · trivial

theorem compactQueries (n s : Nat) (bs : Bits) (length : bs.length = 2^n) :
    safe (finiteTruth n s) (compact n s (3*size n s)) (algorithm n s bs) := by
  have pos : 0 < (space n s (errors [])).length :=
    List.length_pos_iff.mpr (List.ne_nil_of_mem ((inPool _ _ _).mpr (constantValid n s)))
  have live : truth n s (.live (errors [])) = true := (truthIff _ _ _).mpr pos
  have bound : 3^(3*size n s)*(space n s (errors [])).length < 4^(3*size n s) := by
    have le := (sub n s (errors [])).length_le
    rw [wordCount] at le
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ le) ?_
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    apply Nat.pow_lt_pow_left (by decide)
    unfold size width; omega
  have v : validHistory n s (3*size n s) [] := by simp [validHistory,validErrors,errors]
  obtain ⟨ok,l⟩ := safeBuild n s _ _ v.1 pos
  rw [finiteCorrect,algorithm,restart,safe,live,if_pos rfl]
  exact ⟨v.1,safeChain _ _ _ _ ok (safeStream n s _ bs 0 _ [] _ (by simpa)
    v (by simp) l (phase _ _ _ pos).2 pos bound)⟩

#print axioms compactQueries
end MCSP.Streaming
