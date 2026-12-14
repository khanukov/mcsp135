import Std

namespace MCSP
abbrev Table := Nat → Bool
abbrev Codes := List Table
def keep (v : Codes) (i : Nat) (b : Bool) :=
  v.filter (fun f => f i == b)

-- A terminal predictor or a phase ending at an exception.
inductive Archive where
  | last (h : Table)
  | cut (h : Table) (i : Nat) (b : Bool) (tail : Archive)

def readAt : Archive → Table
  | .last h, x => h x
  | .cut h i b t, x => if x < i then h x else if x = i then b else readAt t x

def cuts : Archive → Nat
  | .last _ => 0
  | .cut _ _ _ t => cuts t + 1

variable (build : Codes → Table)
def scan (i : Nat) (v : Codes) (h : Table) : List Bool → Archive
  | [] => .last h
  | b :: bs =>
    if h i = b then scan (i+1) v h bs
    else
      let w := keep v i b
      .cut h i b (scan (i+1) w (build w) bs)

theorem past (bs : List Bool) (i x : Nat) (v : Codes) (h : Table) (lt : x < i) :
    readAt (scan build i v h bs) x = h x := by
  induction bs generalizing i v h with
  | nil => rfl
  | cons b bs ih =>
    simp only [scan]
    split
    · exact ih _ _ _ (by omega)
    · simp [readAt, lt]

theorem decode (bs : List Bool) (i j : Nat) (v : Codes) (h : Table)
    (hj : j < bs.length) :
    readAt (scan build i v h bs) (i+j) = bs[j] := by
  induction bs generalizing i j v h with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [scan, Nat.add_zero, List.getElem_cons_zero]
      split
      · rename_i e
        exact (past build bs (i+1) i v h (by omega)).trans e
      · simp [readAt]
    | succ j =>
      rw [List.getElem_cons_succ, show i+j.succ = i+1+j by omega]
      simp only [scan]
      split
      · exact ih _ _ _ _ (by simpa using hj)
      · rw [readAt, if_neg (by omega), if_neg (by omega)]
        exact ih _ _ _ _ (by simpa using hj)

def Good (build : Codes → Table) : Prop :=
  ∀ v i b, build v i ≠ b → 4 * (keep v i b).length ≤ 3 * v.length

-- Stop before the first empty space. A separate trace below counts that cut.
def run (i : Nat) (v : Codes) : List Bool → Option Archive
  | [] => some (.last (build v))
  | b :: bs =>
    if build v i = b then run (i+1) v bs
    else
      let w := keep v i b
      if w.isEmpty then none else (run (i+1) w bs).map (.cut (build v) i b)

theorem success (bs : List Bool) (i : Nat) (v : Codes) (a : Archive)
    (e : run build i v bs = some a) : a = scan build i v (build v) bs := by
  induction bs generalizing i v a with
  | nil => simpa [run, scan] using e.symm
  | cons b bs ih =>
    simp only [run] at e
    simp only [scan]
    split at e <;> rename_i he
    · rw [if_pos he]
      exact ih _ _ _ e
    · rw [if_neg he]
      split at e
      · contradiction
      · cases ht : run build (i+1) (keep v i b) bs with
        | none => simp [ht] at e
        | some t =>
          simp [ht] at e
          subst a
          rw [ih _ _ _ ht]

theorem survives (bs : List Bool) (i : Nat) (v : Codes) (f : Table)
    (mem : f ∈ v) (ok : ∀ j (hj : j < bs.length), f (i+j) = bs[j]) :
    ∃ a, run build i v bs = some a := by
  induction bs generalizing i v with
  | nil => exact ⟨_, rfl⟩
  | cons b bs ih =>
    have tail : ∀ j (hj : j < bs.length), f (i+1+j) = bs[j] := by
      intro j hj
      rw [show i+1+j = i+j.succ by omega]
      exact ok _ (by simpa using hj)
    simp only [run]
    split
    · exact ih _ _ mem tail
    · have hf : f ∈ keep v i b := List.mem_filter.mpr ⟨mem, by simpa using ok 0 (by simp)⟩
      have ne := List.ne_nil_of_mem hf
      obtain ⟨a, ha⟩ := ih _ _ hf tail
      simp [ne, ha]

def cost (i : Nat) (v : Codes) : List Bool → Nat
  | [] => 0
  | b :: bs =>
    if build v i = b then cost (i+1) v bs
    else
      let w := keep v i b
      if w.isEmpty then 1 else cost (i+1) w bs + 1

theorem budget (g : Good build) (bs : List Bool) (i k : Nat) (v : Codes)
    (hv : 3^k * v.length < 4^k) (pos : 0 < v.length) :
    cost build i v bs ≤ k := by
  induction bs generalizing i k v with
  | nil => simp [cost]
  | cons b bs ih =>
    cases k with
    | zero => rw [Nat.pow_zero, Nat.one_mul] at hv; omega
    | succ k =>
      simp only [cost]
      split
      · exact ih _ _ _ hv pos
      · rename_i e
        split
        · omega
        · rename_i ne
          have le := Nat.mul_le_mul_left (3^k) (g v i b e)
          rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (4^k)] at hv
          rw [← Nat.mul_assoc, Nat.mul_comm (3^k) 4, Nat.mul_assoc] at le
          have next : 3^k * (keep v i b).length < 4^k := by omega
          simp at ne
          exact Nat.succ_le_succ (ih _ _ _ next (List.length_pos_iff.mpr ne))

theorem mistakes (g : Good build) (bs : List Bool) (L : Nat) (v : Codes)
    (hv : v.length ≤ 2^L) (pos : 0 < v.length) (hp : 0 < L) :
    cost build 0 v bs ≤ 3*L := by
  apply budget build g _ _ _ _ _ pos
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) ?_
  rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hp)

def agrees (f : Table) (bs : List Bool) :=
  ∀ j (hj : j < bs.length), f j = bs[j]

def accepts (v : Codes) (bs : List Bool) (f : Table) :=
  ∃ a, run build 0 v bs = some a ∧ f ∈ v ∧
    ∀ j, j < bs.length → f j = readAt a j

theorem exactSearch (v : Codes) (bs : List Bool) (f : Table) :
    accepts build v bs f ↔ f ∈ v ∧ agrees f bs := by
  constructor
  · rintro ⟨a, ha, mem, eq⟩
    refine ⟨mem, fun j hj => ?_⟩
    rw [eq j hj, success build bs 0 v a ha]
    simpa using decode build bs 0 j v (build v) hj
  · rintro ⟨mem, ok⟩
    obtain ⟨a, ha⟩ := survives build bs 0 v f mem (by simpa [agrees] using ok)
    refine ⟨a, ha, mem, fun j hj => ?_⟩
    rw [ok j hj, success build bs 0 v a ha]
    symm
    simpa using decode build bs 0 j v (build v) hj

#print axioms decode
#print axioms exactSearch
#print axioms mistakes
end MCSP

namespace MCSP
def vote (v : Codes) (i : Nat) : Bool :=
  decide ((keep v i false).length ≤ (keep v i true).length)

theorem splitCount (v : Codes) (i : Nat) :
    (keep v i false).length + (keep v i true).length = v.length := by
  induction v with
  | nil => rfl
  | cons f fs ih =>
    unfold keep at *
    cases h : f i <;> simp [h] at * <;> omega

theorem voteGood : Good vote := by
  intro v i b e
  have h := splitCount v i
  cases b <;> simp [vote] at e <;> omega

theorem voteBound (bs : List Bool) (L : Nat) (v : Codes)
    (hv : v.length ≤ 2^L) (pos : 0 < v.length) (hp : 0 < L) :
    cost vote 0 v bs ≤ 3*L :=
  mistakes vote voteGood bs L v hv pos hp

#print axioms voteBound
#print axioms survives
#print axioms success
#print axioms budget
#print axioms voteGood
#print axioms splitCount
#print axioms past
end MCSP
