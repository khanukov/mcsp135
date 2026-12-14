import MCSP.Streaming
namespace MCSP
namespace Streaming

def consistentCode (n s : Nat) (es : Errors) (c : Bits) :=
  valid n s c && es.all (fun p => circuit n s c p.1 == p.2)

theorem compactSpace (n s : Nat) (es : Errors) (c : Bits) :
    c ∈ space n s es ↔ consistentCode n s es c = true := by
  induction es with
  | nil => simp [space,inPool,consistentCode]
  | cons p es ih =>
    rcases p with ⟨i,b⟩
    rw [space,List.mem_filter,ih]
    simp [consistentCode,and_assoc,and_left_comm,and_comm]

theorem spaceWidth (n s : Nat) (es : Errors) (c : Bits) (h : c ∈ space n s es) :
    c.length = size n s := (wordMem _ _).mp ((sub _ _ _).subset h)

theorem chunkCount (L k : Nat) (x : Bits) : (chunks L x k).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [chunks,ih]

def checkPower (L : Nat) (good : Bits → Bool) (x : Bits) : Nat → Bool
  | 0 => x.isEmpty
  | k+1 => good (x.take L) && checkPower L good (x.drop L) k

theorem compactPower (L : Nat) (good : Bits → Bool) (vs : List Bits)
    (widths : ∀ v ∈ vs, v.length = L) (spec : ∀ v, v ∈ vs ↔ good v = true)
    (x : Bits) (k : Nat) : x ∈ powerSet vs k ↔ checkPower L good x k = true := by
  induction k generalizing x with
  | zero => simp [powerSet,checkPower]
  | succ k ih =>
    rw [powerSet,checkPower,Bool.and_eq_true,← spec,← ih]
    constructor
    · intro hx
      obtain ⟨c,hc,hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      rw [← widths c hc,List.take_left,List.drop_left]
      exact ⟨hc,hu⟩
    · rintro ⟨hc,hu⟩
      exact List.mem_flatMap.mpr ⟨x.take L,hc,List.mem_map.mpr ⟨x.drop L,hu,List.take_append_drop _ _⟩⟩

def challenge (p : Bits → Bool) : List Matrix → List Bits → Bits → Bool
  | [], [], _ => true
  | m::ms, y::ys, x => p y && (y != x) && hits m (x,y) && challenge p ms ys x
  | _, _, _ => false

theorem challengeEq (p : Bits → Bool) (vs : List Bits) (mem : ∀ x, x ∈ vs ↔ p x = true)
    (ms : List Matrix) (ys : List Bits) (x : Bits) :
    challenge p ms ys x = rivals ms ys x vs := by
  induction ms generalizing ys with
  | nil => cases ys <;> rfl
  | cons m ms ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h : p y = vs.contains y := by apply Bool.eq_iff_iff.mpr; simp [mem]
      rw [challenge,rivals,h,ih]

theorem rivalWidth (d : Nat) (vs : List Bits) (w : ∀ v ∈ vs, v.length = d)
    (ms : List Matrix) (ys : List Bits) (x : Bits) (bad : rivals ms ys x vs = true) :
    ys ∈ tuples (words d) ms.length := by
  induction ms generalizing ys with
  | nil => cases ys <;> simp_all [rivals,tuples]
  | cons m ms ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [rivals,Bool.and_eq_true,List.contains_iff] at bad
      exact List.mem_flatMap.mpr ⟨y,(wordMem _ _).mpr (w y bad.1.1.1),List.mem_map_of_mem (ih ys bad.2)⟩

def dim (n s : Nat) := tDim n (size n s)*size n s
def count (n s : Nat) := n + dim n s + 2

def testBad (n s : Nat) (es : Errors) (z : Bits) (i : Nat) (x : Bits) :=
  checkPower (size n s) (fun c => consistentCode n s es c &&
    (circuit n s c i != predAt n s z i)) x (tDim n (size n s))

def group (n s : Nat) (es : Errors) (z : Bits) (i : Nat) :=
  powerSet (badCodes (circuit n s) (space n s es) ((inst n s es).candidate z) i)
    (tDim n (size n s))

theorem groupWidth (n s : Nat) (es : Errors) (z : Bits) (i : Nat) :
    ∀ x ∈ group n s es z i, x.length = dim n s :=
  powerWidth _ _ _ (fun c hc => spaceWidth n s es c (List.mem_filter.mp hc).1)

theorem groupSpec (n s : Nat) (es : Errors) (z : Bits) (i : Nat) (x : Bits) :
    x ∈ group n s es z i ↔ testBad n s es z i x = true := by
  apply compactPower
  · exact fun c hc => spaceWidth n s es c (List.mem_filter.mp hc).1
  · intro c
    rw [badCodes,List.mem_filter,compactSpace,Bool.and_eq_true]
    rfl

def matrixTest (n s : Nat) (es : Errors) (z : Bits) (ms : List Matrix)
    (i : Nat) (x : Bits) (ys : List Bits) :=
  !(testBad n s es z i x && challenge (testBad n s es z i) ms ys x)

def bounded (n s : Nat) (es : Errors) (k : Nat) (z : Bits) :=
  (chunks (size n s) z (K n)).all (consistentCode n s es) = true ∧
  ∃ ms ∈ tuples (tuples (words (dim n s)) k) (count n s),
    ∀ i < 2^n, ∀ x ∈ words (dim n s), ∀ ys ∈ tuples (words (dim n s)) (count n s),
      matrixTest n s es z ms i x ys = true

theorem boundedSpec (n s : Nat) (es : Errors) (k : Nat) (z : Bits) :
    (inst n s es).witness k z ↔ z.length = K n * size n s ∧ bounded n s es k z := by
  constructor
  · rintro ⟨l,sub,_,ms,hm,all⟩
    refine ⟨l,List.all_eq_true.mpr (fun c hc => (compactSpace _ _ _ _).mp (sub c hc)),ms,hm,?_⟩
    intro i hi x _ ys _
    have mem : group n s es z i ∈ fam (circuit n s) (space n s es) ((inst n s es).candidate z)
        n (size n s) := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    unfold matrixTest
    rw [challengeEq _ _ (groupSpec n s es z i)]
    by_cases hx : x ∈ group n s es z i
    · rw [all _ mem x hx ys]; simp
    · simp [mt (groupSpec n s es z i x).mpr hx]
  · rintro ⟨l,sub,ms,hm,all⟩
    have sub' : ∀ c ∈ chunks (size n s) z (K n), c ∈ space n s es :=
      fun c hc => (compactSpace _ _ _ _).mpr (List.all_eq_true.mp sub c hc)
    refine ⟨l,sub',(memTuples _ _ _).mpr ⟨?_,?_⟩,ms,hm,?_⟩
    · rw [Instance.candidate,List.length_map,chunkCount]
    · intro f hf
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf
      exact List.mem_map_of_mem (sub' c hc)
    · intro vs hv x hx ys
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      change x ∈ group n s es z i at hx
      change rivals ms ys x (group n s es z i) = false
      apply Bool.eq_false_iff.mpr
      intro bad
      have h := rivalWidth _ _ (groupWidth n s es z i) _ _ _ bad
      rw [((memTuples _ _ _).mp hm).1] at h
      have t := all i (List.mem_range.mp hi) x ((wordMem _ _).mpr (groupWidth _ _ _ _ _ _ hx)) ys h
      rw [matrixTest,challengeEq _ _ (groupSpec n s es z i),bad,(groupSpec _ _ _ _ _ _).mp hx] at t
      contradiction

-- Finite semantics by exhaustive enumeration. Only the leaf tests are local.
def check (n s : Nat) (es : Errors) (k : Nat) (z : Bits) :=
  (chunks (size n s) z (K n)).all (consistentCode n s es) &&
  (tuples (tuples (words (dim n s)) k) (count n s)).any fun ms =>
    (List.range (2^n)).all fun i =>
      (words (dim n s)).all fun x =>
        (tuples (words (dim n s)) (count n s)).all fun ys => matrixTest n s es z ms i x ys

theorem checkSpec (n s : Nat) (es : Errors) (k : Nat) (z : Bits) :
    check n s es k z = true ↔ bounded n s es k z := by
  unfold check bounded
  rw [Bool.and_eq_true,List.any_eq_true]
  simp only [List.all_eq_true,List.mem_range]

def acceptExt (l : Nat) (p : Bits) (test : Bits → Bool) :=
  decide (p.length ≤ l) && (words (l-p.length)).any (fun u => test (p++u))

theorem extSpec (l : Nat) (p : Bits) (test : Bits → Bool) :
    acceptExt l p test = true ↔ ∃ u : Bits, (p++u).length = l ∧ test (p++u) = true := by
  simp only [acceptExt,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,wordMem,List.length_append]
  constructor
  · rintro ⟨le,u,h,t⟩
    exact ⟨u,by omega,t⟩
  · rintro ⟨u,h,t⟩
    exact ⟨by omega,u,by omega,t⟩

def finiteTruth (n s : Nat) : Query → Bool
  | .live es => (words (size n s)).any (consistentCode n s es)
  | .build es (.below j) => (List.range (j+1)).any fun k =>
      (words (K n * size n s)).any (check n s es k)
  | .build es (.prefixQ k p) => acceptExt (K n*size n s) p (check n s es k)
  | .finish h x p => acceptExt (size n s) p fun c =>
      valid n s c && (List.range (2^n)).all fun i => circuit n s c i == read n s h x i

theorem finiteCorrect (n s : Nat) : finiteTruth n s = truth n s := by
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [truthIff]
  cases q with
  | live es =>
    rw [finiteTruth,List.any_eq_true,meaning]
    constructor
    · rintro ⟨c,_,hc⟩
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem ((compactSpace _ _ _ _).mpr hc))
    · intro pos
      obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
      exact ⟨c,(sub _ _ _).subset hc,(compactSpace _ _ _ _).mp hc⟩
  | build es q =>
    cases q with
    | below j =>
      simp only [finiteTruth,meaning,Instance.meaning,List.any_eq_true,List.mem_range,
        Nat.lt_succ_iff,wordMem,checkSpec,boundedSpec]
    | prefixQ k p =>
      simp only [finiteTruth,meaning,Instance.meaning,extSpec,checkSpec,boundedSpec]
  | finish h x p =>
    simp only [finiteTruth,meaning,extSpec,Bool.and_eq_true,List.all_eq_true,List.mem_range,
      beq_iff_eq,exactCode]
    constructor
    · rintro ⟨u,_,ok⟩
      exact ⟨u,ok⟩
    · rintro ⟨u,v,ok⟩
      exact ⟨u,spaceWidth n s [] _ ((inPool _ _ _).mpr v),v,ok⟩

open Program

theorem verifiedQueries (n s : Nat) (bs : Bits) (length : bs.length = 2^n) :
    calls (finiteTruth n s) (algorithm n s bs) ≤ (3*size n s+1)*price n s + (size n s+1) ∧
    result (solves n s bs) (runQ (finiteTruth n s) (algorithm n s bs)) := by
  rw [finiteCorrect]
  exact streamingMCSP n s bs length

#print axioms verifiedQueries
end Streaming
end MCSP
