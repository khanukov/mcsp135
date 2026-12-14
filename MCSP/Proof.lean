import MCSP
namespace MCSP

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    total (x::xs) f = f x + total xs f := by simp [total]

theorem addTotal {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons, total_cons, total_cons, ih]; omega

theorem average {α : Type} (xs : List α) (f : α → Nat) (b : Nat)
    (p : 0 < xs.length) (h : total xs f ≤ xs.length * b) :
    ∃ x ∈ xs, f x ≤ b := by
  induction xs with
  | nil => simp at p
  | cons x xs ih =>
    rw [total_cons, List.length_cons, Nat.succ_mul] at h
    by_cases e : f x ≤ b
    · exact ⟨x, by simp, e⟩
    have pos : 0 < xs.length := by
      cases xs with
      | nil => simp [total] at h; omega
      | cons => simp
    obtain ⟨y, hy, le⟩ := ih pos (by omega)
    exact ⟨y, List.mem_cons_of_mem _ hy, le⟩

abbrev Point := Nat × Bool
def weight (v a : Codes) (p : Point) :=
  if 5*v.length < 8*(keep v p.1 p.2).length then 2^(keep a p.1 (!p.2)).length else 0

theorem weightStep (v a : Codes) (p : Point) (c : Table) :
    weight v (c::a) p = weight v a p + if c p.1 = !p.2 then weight v a p else 0 := by
  rcases p with ⟨i,b⟩
  cases b <;> cases h : c i <;> simp [weight,keep,h,Nat.pow_succ] <;> split <;> omega

theorem oneSum (v a u : Codes) (p : Point) :
    total u (fun c => 8 * weight v (c::a) p) =
      (8*u.length + 8*(keep u p.1 (!p.2)).length) * weight v a p := by
  induction u with
  | nil => simp [total,keep]
  | cons c u ih =>
    rw [total_cons, ih, weightStep, List.length_cons]
    have k : (keep (c::u) p.1 (!p.2)).length =
        (keep u p.1 (!p.2)).length + if c p.1 = !p.2 then 1 else 0 := by
      simp only [keep,List.filter_cons,beq_iff_eq]
      split <;> simp
    rw [k]
    split <;> simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_zero,Nat.zero_mul,
      Nat.mul_assoc] <;> omega

theorem oneBound (v a : Codes) (p : Point) :
    total v (fun c => 8 * weight v (c::a) p) ≤ v.length * (11 * weight v a p) := by
  rw [oneSum, ← Nat.mul_assoc]
  by_cases e : 5*v.length < 8*(keep v p.1 p.2).length
  · apply Nat.mul_le_mul_right
    have h := splitCount v p.1
    cases b : p.2 <;> simp [b] at e ⊢ <;> omega
  · simp [weight,e]

theorem allBound (v a : Codes) (ps : List Point) :
    total v (fun c => 8 * total ps (weight v (c::a))) ≤
      v.length * (11 * total ps (weight v a)) := by
  induction ps with
  | nil =>
    induction v <;> simp_all [total]
  | cons p ps ih =>
    simp only [total_cons,Nat.mul_add]
    rw [addTotal]
    exact Nat.add_le_add (oneBound v a p) ih

theorem sample (v : Codes) (pos : 0 < v.length) (ps : List Point) (k : Nat) :
    ∃ a : Codes, a.length = k ∧ (∀ c ∈ a, c ∈ v) ∧
      8^k * total ps (weight v a) ≤ 11^k * ps.length := by
  induction k with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    simp only [Nat.pow_zero,Nat.one_mul]
    induction ps with
    | nil => exact Nat.le_refl _
    | cons p ps ih =>
      rw [total_cons,List.length_cons]
      have h : weight v [] p ≤ 1 := by simp [weight, keep]; split <;> decide
      omega
  | succ k ih =>
    obtain ⟨a,ha,sub,le⟩ := ih
    obtain ⟨c,hc,step⟩ := average _ _ _ pos (allBound v a ps)
    refine ⟨c::a,by simp [ha],by simp [hc]; exact sub,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ,Nat.mul_comm (11^k),Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ step) ?_
    rw [← Nat.mul_assoc,Nat.mul_comm (8^k),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ le

def K (n : Nat) := 256*(n+1)+1

theorem gap (n : Nat) :
    11^K n * (2*2^n) < 8^K n * 2^(128*(n+1)) := by
  have e : 11^256 * 2 < 8^256 * 2^127 := by decide
  have h := Nat.pow_le_pow_left (Nat.le_of_lt e) (n+1)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at h
  have g : 2^(127*(n+1))*2 ≤ 2^(128*(n+1)) := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold K
  rw [Nat.pow_succ 11, Nat.pow_succ 8, Nat.mul_comm 2 (2^n), ← Nat.pow_succ 2 n,
    Nat.mul_comm _ 11, Nat.mul_assoc, Nat.mul_comm _ 8, Nat.mul_assoc]
  have a := Nat.mul_le_mul_left (8^(256*(n+1))) g
  rw [← Nat.mul_assoc] at a
  have p : 0 < 8^(256*(n+1)) := Nat.pow_pos (by decide)
  have q : 0 < 8^(256*(n+1)) * 2^(127*(n+1)) :=
    Nat.mul_pos p (Nat.pow_pos (by decide))
  change 11 * (11^(256*(n+1)) * 2^(n+1)) < _
  omega

def points (N : Nat) := (List.range N).flatMap (fun i => [(i,false),(i,true)])

theorem shortMajority (v : Codes) (pos : 0 < v.length) (n : Nat) :
    ∃ a : Codes, a.length = K n ∧ (∀ c ∈ a, c ∈ v) ∧
      ∀ i < 2^n, ∀ b, vote a i ≠ b → 8*(keep v i b).length ≤ 5*v.length := by
  obtain ⟨a,ha,sub,le⟩ := sample v pos (points (2^n)) (K n)
  refine ⟨a,ha,sub,?_⟩
  have len : (points (2^n)).length = 2*2^n := by
    generalize 2^n = N
    unfold points
    induction N with
    | zero => rfl
    | succ N ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; omega
  rw [len] at le
  intro i hi b wrong
  apply Nat.le_of_not_gt
  intro heavy
  have mem : (i,b) ∈ points (2^n) := by
    apply List.mem_flatMap.mpr
    exact ⟨i,List.mem_range.mpr hi,by cases b <;> simp⟩
  have bound : weight v a (i,b) ≤ total (points (2^n)) (weight v a) := by
    generalize points (2^n) = ps at mem ⊢
    induction ps with
    | nil => simp at mem
    | cons p ps ih =>
      rw [total_cons]
      rcases List.mem_cons.mp mem with h|h
      · rw [h]; omega
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  have counts := splitCount a i
  have large : 128*(n+1) ≤ (keep a i (!b)).length := by
    unfold K at ha
    cases b <;> simp [vote] at wrong ⊢ <;> omega
  simp only [weight,if_pos heavy] at bound
  have low := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) large) bound
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ low) le) (gap n)

def tuples {α : Type} (v : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => v.flatMap fun c => (tuples v k).map (c :: ·)

theorem memTuples {α : Type} (v a : List α) (k : Nat) :
    a ∈ tuples v k ↔ a.length = k ∧ ∀ c ∈ a, c ∈ v := by
  induction k generalizing a with
  | zero => cases a <;> simp [tuples]
  | succ k ih =>
    cases a with
    | nil => simp [tuples]
    | cons c a =>
      simp [tuples,ih]
      exact and_left_comm

def testList (v a : Codes) (n : Nat) :=
  (points (2^n)).all fun p =>
    decide (vote a p.1 ≠ p.2 → 8*(keep v p.1 p.2).length ≤ 5*v.length)

def select (n : Nat) (v : Codes) :=
  ((tuples v (K n)).find? (fun a => testList v a n)).getD []

theorem selected (n : Nat) (v : Codes) (pos : 0 < v.length) :
    select n v ∈ tuples v (K n) ∧ testList v (select n v) n = true := by
  obtain ⟨a,len,sub,ok⟩ := shortMajority v pos n
  have found : testList v a n = true := by
    apply List.all_eq_true.mpr
    rintro ⟨i,b⟩ mem
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp mem
    simp at h
    simp only [decide_eq_true_eq]
    apply ok
    simp at hj
    rcases h with h|h <;> simp_all
  unfold select
  cases e : (tuples v (K n)).find? (fun a => testList v a n) with
  | none => exact False.elim (List.find?_eq_none.mp e a ((memTuples _ _ _).mpr ⟨len,sub⟩) found)
  | some a =>
    have t := List.find?_some e
    exact ⟨List.mem_of_find?_eq_some e,t⟩

def buildSmall (n : Nat) (v : Codes) (i : Nat) :=
  if i < 2^n then vote (select n v) i else vote v i

theorem smallGood (n : Nat) : Good (buildSmall n) := by
  intro v i b e
  by_cases pos : 0 < v.length
  · unfold buildSmall at e
    split at e
    · rename_i hi
      have h := (selected n v pos).2
      have mem : (i,b) ∈ points (2^n) :=
        List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by cases b <;> simp⟩
      have l := List.all_eq_true.mp h (i,b) mem
      simp only [decide_eq_true_eq] at l
      specialize l e
      omega
    · exact voteGood v i b e
  · cases v <;> simp_all [keep]

def same (N : Nat) (f : Table) (a : Archive) :=
  (List.range N).all fun j => f j == readAt a j

def search {α : Type} (eval : α → Table) (pool : List α) (build : Codes → Table)
    (bs : List Bool) : Option α :=
  match run build 0 (pool.map eval) bs with
  | none => none
  | some a => pool.find? fun c => same bs.length (eval c) a

theorem searchSpec {α : Type} (eval : α → Table) (pool : List α)
    (build : Codes → Table) (bs : List Bool) :
    match search eval pool build bs with
    | some c => c ∈ pool ∧ agrees (eval c) bs
    | none => ∀ c ∈ pool, ¬ agrees (eval c) bs := by
  unfold search
  cases e : run build 0 (pool.map eval) bs with
  | none =>
    intro c hc h
    obtain ⟨a,ha,_⟩ := (exactSearch build (pool.map eval) bs (eval c)).mpr
      ⟨List.mem_map_of_mem hc,h⟩
    simp [e] at ha
  | some a =>
    simp only
    cases h : pool.find? (fun c => same bs.length (eval c) a) with
    | none =>
      intro c hc ok
      obtain ⟨t,ht,_,eq⟩ := (exactSearch build (pool.map eval) bs (eval c)).mpr
        ⟨List.mem_map_of_mem hc,ok⟩
      rw [e] at ht
      cases ht
      apply List.find?_eq_none.mp h c hc
      simpa [same] using eq
    | some c =>
      have hc := List.mem_of_find?_eq_some h
      have eq := List.find?_some h
      simp [same] at eq
      exact ⟨hc, ((exactSearch build (pool.map eval) bs (eval c)).mp
        ⟨a,e,List.mem_map_of_mem hc,eq⟩).2⟩

theorem tupleCount {α : Type} (v : List α) (k : Nat) :
    (tuples v k).length = v.length^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have aux (u : List α) :
        (u.flatMap fun c => (tuples v k).map (c :: ·)).length =
        (tuples v k).length * u.length := by
      induction u with
      | nil => simp
      | cons c u h =>
        rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,
          Nat.mul_succ,Nat.add_comm]
    rw [tuples,aux,ih,Nat.pow_succ]

abbrev Bits := List Bool
def number (bs : Bits) := bs.foldl (fun x b => 2*x + b.toNat) 0
def zeros (bs : Bits) := bs.all (!·)
def gateValue (op a b : Nat) (wires : Bits) : Option Bool := do
  let x ← wires[a]?
  match op with
  | 0 => return x && (← wires[b]?)
  | 1 => return x || (← wires[b]?)
  | 2 => if b = 0 then return !x else none
  | _ => none

def slots (w : Nat) (out : Nat) (fields wires : Bits) : Nat → Option Bool
  | 0 => if zeros fields then wires[out]? else none
  | k+1 => do
    let op := number (fields.take 2)
    let a := number ((fields.drop 2).take w)
    let b := number ((fields.drop (2+w)).take w)
    let x ← gateValue op a b wires
    slots w out (fields.drop (2+2*w)) (wires ++ [x]) k

def width (n s : Nat) := Nat.log2 (n+s+1) + 1
def size (n s : Nat) := 2 * width n s + s * (2+2*width n s)

def parse (n s : Nat) (code : Bits) (i : Nat) : Option Bool :=
  let w := width n s
  let g := number (code.take w)
  let out := number ((code.drop w).take w)
  if code.length = size n s ∧ g ≤ s then
    slots w out (code.drop (2*w)) ([false,true] ++ (List.range n).map i.testBit) g
  else none

def valid (n s : Nat) (code : Bits) := (parse n s code 0).isSome
def circuit (n s : Nat) (code : Bits) (i : Nat) := (parse n s code i).getD false

def poolOf (n s : Nat) :=
  (tuples [false,true] (size n s)).filter (valid n s)

theorem inPool (n s : Nat) (c : Bits) :
    c ∈ poolOf n s ↔ valid n s c = true := by
  rw [poolOf,List.mem_filter,memTuples]
  refine ⟨fun h => h.2, fun h => ⟨⟨?_,?_⟩,h⟩⟩
  · unfold valid parse at h
    dsimp only at h
    split at h
    · rename_i p; exact p.1
    · contradiction
  · intro b _
    cases b <;> simp

theorem slotsDefined (w out k : Nat) (fields xs ys : Bits) (len : xs.length = ys.length) :
    (slots w out fields xs k).isSome = (slots w out fields ys k).isSome := by
  induction k generalizing fields xs ys with
  | zero => rw [slots,slots]; split <;> apply Bool.eq_iff_iff.mpr <;> simp [len]
  | succ k ih =>
    have aux (op a b : Nat) :
        (gateValue op a b xs).isSome = (gateValue op a b ys).isSome := by
      unfold gateValue
      cases hx : xs[a]? <;> cases hy : ys[a]? <;> simp
      all_goals
        try have h := congrArg Option.isSome hx
            have g := congrArg Option.isSome hy
            simp [len] at h g
            omega
      split
      all_goals try split <;> rfl
      all_goals try rfl
      all_goals cases hx2 : xs[b]? <;> cases hy2 : ys[b]? <;> simp
      all_goals
        have h := congrArg Option.isSome hx2
        have g := congrArg Option.isSome hy2
        simp [len] at h g
        omega
    rw [slots,slots]
    generalize number (fields.take 2) = op
    generalize number ((fields.drop 2).take w) = a
    generalize number ((fields.drop (2+w)).take w) = b
    specialize aux op a b
    cases hx : gateValue op a b xs <;> cases hy : gateValue op a b ys <;>
      simp [hx,hy] at aux ⊢
    exact ih _ _ _ (by simp [len])

theorem parseTotal (n s : Nat) (c : Bits) (i : Nat) :
    (parse n s c i).isSome = valid n s c := by
  unfold valid parse
  dsimp only
  split
  · apply slotsDefined
    simp
  · rfl

theorem zeroNumber (k : Nat) : number (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ]; exact ih

theorem constantValid (n s : Nat) :
    valid n s (List.replicate (size n s) false) = true := by
  simp [valid,parse,List.take_replicate,List.drop_replicate,zeroNumber,slots,zeros]

def solves (n s : Nat) (bs c : Bits) :=
  valid n s c = true ∧ ∀ i (hi : i < bs.length), parse n s c i = some bs[i]

def answer (n s : Nat) (bs : Bits) :=
  search (circuit n s) (poolOf n s) (buildSmall n) bs

theorem solution (n s : Nat) (bs c : Bits) :
    solves n s bs c ↔ c ∈ poolOf n s ∧ agrees (circuit n s c) bs := by
  rw [inPool]
  apply and_congr_right
  intro h
  unfold agrees circuit
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have e := (parseTotal n s c i).trans h
  cases g : parse n s c i <;> simp [g] at e ⊢

theorem mcsp (n s : Nat) (bs : Bits) :
    (match answer n s bs with
    | some c => solves n s bs c
    | none => ∀ c, ¬ solves n s bs c) ∧
    cost (buildSmall n) 0 ((poolOf n s).map (circuit n s)) bs ≤ 3 * size n s := by
  constructor
  · have spec := searchSpec (circuit n s) (poolOf n s) (buildSmall n) bs
    unfold answer
    cases e : search (circuit n s) (poolOf n s) (buildSmall n) bs <;>
      simp [e,solution] at spec ⊢ <;> exact spec
  · apply mistakes _ (smallGood n)
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [tupleCount]; exact Nat.le_refl _)
    · rw [List.length_map]
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem ((inPool _ _ _).mpr (constantValid n s)))
    · unfold size width; omega

end MCSP
