import MCSP.Proof
namespace MCSP
def words (d : Nat) := tuples [false,true] d

theorem wordCount (d : Nat) : (words d).length = 2^d := tupleCount _ _
theorem wordMem (d : Nat) (u : Bits) : u ∈ words d ↔ u.length = d := by
  rw [words,memTuples]
  exact ⟨And.left,fun h => ⟨h,by intro b _; cases b <;> simp⟩⟩

def dot : Bits → Bits → Bool
  | r::rs, x::xs => (r && x) ^^ dot rs xs
  | _, _ => false

theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs++ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [List.cons_append,total_cons,total_cons,ih,Nat.add_assoc]

theorem total_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by simp [total,Function.comp_def]

theorem totalOne {α : Type} (xs : List α) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total_cons,ih,List.length_cons,Nat.add_comm]

theorem halfRows (d : Nat) (x y : Bits) (hx : x.length = d) (hy : y.length = d)
    (ne : x ≠ y) :
    total (words d) (fun r => if dot r x = dot r y then 2 else 0) = (words d).length := by
  induction d generalizing x y with
  | zero => simp at hx hy; exact (ne (hx.trans hy.symm)).elim
  | succ d ih =>
    cases x with
    | nil => contradiction
    | cons a x =>
      cases y with
      | nil => contradiction
      | cons b y =>
        have eq : words (d+1) = (words d).map (false :: ·) ++ (words d).map (true :: ·) := by
          simp [words,tuples]
        simp at hx hy
        rw [eq,total_append,total_map,total_map,List.length_append,List.length_map,List.length_map]
        by_cases e : a = b
        · subst b
          have h := ih x y hx hy (by intro h; exact ne (by rw [h]))
          cases a <;> simp [dot,h]
        · rw [← addTotal]
          have p : ∀ r : Bits, (if dot (false::r) (a::x) = dot (false::r) (b::y) then 2 else 0) +
              (if dot (true::r) (a::x) = dot (true::r) (b::y) then 2 else 0) = 1+1 := by
            intro r
            simp only [dot]
            cases a <;> cases b <;> first | contradiction | (by_cases u : dot r x = true <;> by_cases v : dot r y = true <;> simp [Bool.eq_false_iff.mpr,u,v] at *)
          simp only [p]
          rw [addTotal,totalOne]

theorem totalSwap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [total_cons,Nat.zero_add,← ih]
  | cons x xs ih =>
    simp only [total_cons]
    rw [addTotal,ih]

theorem scale {α : Type} (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total_cons,total_cons,ih,Nat.mul_add]

abbrev Pair := Bits × Bits
def collide (r : Bits) (p : Pair) := dot r p.1 == dot r p.2

theorem pickRow (d : Nat) (ps : List Pair)
    (good : ∀ p ∈ ps, p.1.length = d ∧ p.2.length = d ∧ p.1 ≠ p.2) :
    ∃ r ∈ words d, 2*(ps.filter (collide r)).length ≤ ps.length := by
  apply average (words d) (fun r => 2*(ps.filter (collide r)).length) ps.length
    (by rw [wordCount]; exact Nat.pow_pos (by decide))
  induction ps with
  | nil =>
    simp only [List.filter_nil,List.length_nil,Nat.mul_zero]
    generalize words d = rs
    induction rs <;> simp_all [total]
  | cons p ps ih =>
    obtain ⟨hx,hy,ne⟩ := good p (by simp)
    specialize ih (fun q h => good q (by simp [h]))
    have h : ∀ r, 2*((p::ps).filter (collide r)).length =
        (if dot r p.1 = dot r p.2 then 2 else 0) + 2*(ps.filter (collide r)).length := by
      intro r
      rw [List.filter_cons]
      simp only [collide,beq_iff_eq]
      split <;> simp <;> omega
    simp only [h]
    rw [addTotal,halfRows d _ _ hx hy ne,List.length_cons,Nat.mul_succ]
    omega

abbrev Matrix := List Bits
def image (m : Matrix) (x : Bits) := m.map (fun r => dot r x)
def hits (m : Matrix) (p : Pair) := image m p.1 == image m p.2

theorem pickMatrix (d k : Nat) (ps : List Pair)
    (good : ∀ p ∈ ps, p.1.length = d ∧ p.2.length = d ∧ p.1 ≠ p.2) :
    ∃ m ∈ tuples (words d) k, 2^k * (ps.filter (hits m)).length ≤ ps.length := by
  induction k generalizing ps with
  | zero => exact ⟨[],by simp [tuples],by simp; exact List.length_filter_le _ _⟩
  | succ k ih =>
    obtain ⟨r,hr,le⟩ := pickRow d ps good
    obtain ⟨m,hm,h⟩ := ih (ps.filter (collide r)) (fun p hp => good p (List.mem_filter.mp hp).1)
    refine ⟨r::m,List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem hm⟩,?_⟩
    have eq : hits (r::m) = fun p => collide r p && hits m p := by
      funext p
      apply Bool.eq_iff_iff.mpr
      simp [hits,image,collide]
    rw [List.filter_filter] at h
    simp only [Bool.and_comm (hits m _) (collide r _)] at h
    rw [eq,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    omega

abbrev Task := Bits × List Bits
def jobs (q : Task) := (q.2.filter (· != q.1)).map (q.1, ·)
def misses (m : Matrix) (q : Task) := (jobs q).any (hits m)

theorem pairsBound (qs : List Task) (a : Nat) (h : ∀ q ∈ qs, q.2.length ≤ a) :
    (qs.flatMap jobs).length ≤ a * qs.length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    specialize ih (fun t ht => h t (by simp [ht]))
    have l : (jobs q).length ≤ a := by
      rw [jobs,List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (h q (by simp))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

theorem missedBound (qs : List Task) (m : Matrix) :
    (qs.filter (misses m)).length ≤ ((qs.flatMap jobs).filter (hits m)).length := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,List.filter_cons]
    split
    · rename_i e
      obtain ⟨p,hp,h⟩ := List.any_eq_true.mp e
      have l : 0 < ((jobs q).filter (hits m)).length :=
        List.length_pos_iff.mpr (List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp,h⟩))
      rw [List.length_cons]; omega
    · omega

def shape (d a : Nat) (q : Task) :=
  q.1.length = d ∧ q.2.length ≤ a ∧ ∀ v ∈ q.2, v.length = d

theorem isolate (d k a h : Nat) (cap : 2*a ≤ 2^k) (qs : List Task)
    (good : ∀ q ∈ qs, shape d a q) (len : qs.length < 2^h) :
    ∃ ms ∈ tuples (tuples (words d) k) h, ∀ q ∈ qs, ∃ m ∈ ms, misses m q = false := by
  induction h generalizing qs with
  | zero =>
    rw [Nat.pow_zero] at len
    have z : qs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],by simp [tuples],by simp [z]⟩
  | succ h ih =>
    have ok : ∀ p ∈ qs.flatMap jobs, p.1.length = d ∧ p.2.length = d ∧ p.1 ≠ p.2 := by
      intro p hp
      obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
      obtain ⟨mem,ne⟩ := List.mem_filter.mp hv
      exact ⟨(good q hq).1,(good q hq).2.2 v mem,Ne.symm (by simpa using ne)⟩
    obtain ⟨m,hm,le⟩ := pickMatrix d k _ ok
    have bound := Nat.le_trans (Nat.mul_le_mul_left _ (missedBound qs m))
      (Nat.le_trans le (pairsBound qs a (fun q hq => (good q hq).2.1)))
    have small : (qs.filter (misses m)).length < 2^h := by
      have hi := Nat.mul_le_mul_right qs.length cap
      rw [Nat.mul_assoc] at hi
      have part := Nat.mul_le_mul_left 2 bound
      rw [← Nat.mul_assoc,Nat.mul_comm 2 (2^k),Nat.mul_assoc] at part
      have t := Nat.le_of_mul_le_mul_left (Nat.le_trans part hi) (Nat.pow_pos (by decide))
      rw [Nat.pow_succ] at len
      omega
    obtain ⟨ms,hms,all⟩ := ih _ (fun q hq => good q (List.mem_filter.mp hq).1) small
    refine ⟨m::ms,List.mem_flatMap.mpr ⟨m,hm,List.mem_map_of_mem hms⟩,?_⟩
    intro q hq
    cases e : misses m q with
    | false => exact ⟨m,by simp,e⟩
    | true =>
      obtain ⟨r,hr,eq⟩ := all q (List.mem_filter.mpr ⟨hq,e⟩)
      exact ⟨r,List.mem_cons_of_mem _ hr,eq⟩

theorem tickets {α β : Type} [DecidableEq β] (xs : List α) (ys : List β)
    (r : α → β → Prop) (nd : xs.Nodup)
    (existsTicket : ∀ x ∈ xs, ∃ y ∈ ys, r x y)
    (unique : ∀ x ∈ xs, ∀ z ∈ xs, ∀ y, r x y → r z y → x = z) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨y,hy,rx⟩ := existsTicket x (by simp)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have smaller : ∀ z ∈ xs, ∃ t ∈ ys.erase y, r z t := by
      intro z hz
      obtain ⟨t,ht,rt⟩ := existsTicket z (List.mem_cons_of_mem _ hz)
      have ne : t ≠ y := by
        intro eq
        subst t
        have e := unique x (by simp) z (List.mem_cons_of_mem _ hz) y rx rt
        exact fresh (e.symm ▸ hz)
      exact ⟨t,(List.mem_erase_of_ne ne).mpr ht,rt⟩
    specialize ih (ys.erase y) nd smaller (fun u hu v hv =>
      unique u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))
    rw [List.length_erase_of_mem hy] at ih
    have p := List.length_pos_iff.mpr (List.ne_nil_of_mem hy)
    rw [List.length_cons]; omega

theorem noRival (m : Matrix) (x : Bits) (vs : List Bits) :
    misses m (x,vs) = false ↔ ∀ y ∈ vs, image m x = image m y → x = y := by
  constructor
  · intro h y hy eq
    apply Decidable.byContradiction
    intro ne
    have t : misses m (x,vs) = true :=
      List.any_eq_true.mpr ⟨(x,y),List.mem_map.mpr ⟨y,List.mem_filter.mpr
        ⟨hy,by simpa using Ne.symm ne⟩,rfl⟩,by simpa [hits] using eq⟩
    simp [h] at t
  · intro h
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp t
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨mem,ne⟩ := List.mem_filter.mp hv
    have e := h v mem (by simpa [hits] using hit)
    simp [e] at ne

theorem capacity (d k h : Nat) (ms : List Matrix) (vs : List Bits)
    (shapeM : ms ∈ tuples (tuples (words d) k) h) (nd : vs.Nodup)
    (isolated : ∀ x ∈ vs, ∃ m ∈ ms, misses m (x,vs) = false) :
    vs.length ≤ h * 2^k := by
  obtain ⟨len,hm⟩ := (memTuples _ _ _).mp shapeM
  let slots := ms.flatMap (fun m => (words k).map (m, ·))
  have count : slots.length = h * 2^k := by
    unfold slots
    rw [← len]
    clear isolated hm len shapeM
    induction ms with
    | nil => simp
    | cons m ms ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,wordCount,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [← count]
  apply tickets vs slots (fun x t => misses t.1 (x,vs) = false ∧ image t.1 x = t.2) nd
  · intro x hx
    obtain ⟨m,mem,iso⟩ := isolated x hx
    have ml := ((memTuples _ _ _).mp (hm m mem)).1
    have im : image m x ∈ words k := (wordMem _ _).mpr (by simp [image,ml])
    exact ⟨(m,image m x),List.mem_flatMap.mpr ⟨m,mem,List.mem_map_of_mem im⟩,iso,rfl⟩
  · intro x _ y hy t rx ry
    exact (noRival _ _ _).mp rx.1 y hy (rx.2.trans ry.2.symm)

def rivals : List Matrix → List Bits → Bits → List Bits → Bool
  | [], [], _, _ => true
  | m::ms, y::ys, x, vs => vs.contains y && (y != x) &&
      hits m (x,y) && rivals ms ys x vs
  | _, _, _, _ => false

theorem universalBlock (ms : List Matrix) (x : Bits) (vs : List Bits) :
    (∀ ys, rivals ms ys x vs = false) ↔ ∃ m ∈ ms, misses m (x,vs) = false := by
  induction ms with
  | nil => simp [show ¬ (∀ ys, rivals [] ys x vs = false) from
      fun h => by have := h []; contradiction]
  | cons m ms ih =>
    constructor
    · intro h
      cases e : misses m (x,vs) with
      | false => exact ⟨m,by simp,e⟩
      | true =>
        obtain ⟨p,hp,hit⟩ := List.any_eq_true.mp e
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
        obtain ⟨mem,ne⟩ := List.mem_filter.mp hv
        have tail : ∀ ys, rivals ms ys x vs = false := by
          intro ys
          simpa [rivals,mem,ne,hit] using h (v::ys)
        obtain ⟨r,hr,ok⟩ := ih.mp tail
        exact ⟨r,List.mem_cons_of_mem _ hr,ok⟩
    · rintro ⟨r,hr,ok⟩ ys
      cases ys with
      | nil => rfl
      | cons y ys =>
        rcases List.mem_cons.mp hr with e|e
        · subst r
          apply Bool.eq_false_iff.mpr
          intro bad
          simp only [rivals,Bool.and_eq_true,List.contains_iff] at bad
          obtain ⟨⟨⟨mem,ne⟩,hit⟩,_⟩ := bad
          have t : misses m (x,vs) = true := List.any_eq_true.mpr
            ⟨(x,y),List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨mem,ne⟩,rfl⟩,hit⟩
          simp [t] at ok
        · simp [rivals,ih.mpr ⟨r,e,ok⟩ ys]

def certificate (d k h : Nat) (sets : List (List Bits)) :=
  ∃ ms ∈ tuples (tuples (words d) k) h,
    ∀ vs ∈ sets, ∀ x ∈ vs, ∀ ys, rivals ms ys x vs = false

theorem completeCert (d k h a : Nat) (sets : List (List Bits))
    (ok : ∀ vs ∈ sets, vs.length ≤ a ∧ ∀ x ∈ vs, x.length = d)
    (cap : 2*a ≤ 2^k) (bound : sets.length*a < 2^h) :
    certificate d k h sets := by
  let tasks := sets.flatMap (fun vs => vs.map (fun x => (x,vs)))
  have len : tasks.length ≤ sets.length*a := by
    unfold tasks
    clear bound
    induction sets with
    | nil => simp
    | cons v vs ih =>
      specialize ih (fun w hw => ok w (List.mem_cons_of_mem _ hw))
      have l := (ok v (by simp)).1
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      omega
  have g : ∀ q ∈ tasks, shape d a q := by
    intro q hq
    obtain ⟨v,hv,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact ⟨(ok v hv).2 x hx,ok v hv⟩
  obtain ⟨ms,hm,t⟩ := isolate d k a h cap tasks g (Nat.lt_of_le_of_lt len bound)
  exact ⟨ms,hm,fun vs hv x hx => (universalBlock _ _ _).mpr
    (t (x,vs) (List.mem_flatMap.mpr ⟨vs,hv,List.mem_map_of_mem hx⟩))⟩

theorem soundCert (d k h : Nat) (sets : List (List Bits)) (cert : certificate d k h sets)
    (vs : List Bits) (hv : vs ∈ sets) (nd : vs.Nodup) : vs.length ≤ h * 2^k := by
  obtain ⟨ms,hm,g⟩ := cert
  exact capacity d k h ms vs hm nd (fun x hx => (universalBlock _ _ _).mp (g vs hv x hx))

theorem amplification (d : Nat) (hd : 0 < d) : 140*d*d * 5^(32*d) < 6^(32*d) := by
  have b : 140*d*d < 256^d := by
    induction d with
    | zero => omega
    | succ d ih =>
      rw [Nat.pow_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_mul]
      cases d with
      | zero => decide
      | succ d =>
        specialize ih (by omega)
        have p := Nat.mul_le_mul_left (140*(d+1)) (show 1 ≤ d+1 by omega)
        rw [Nat.mul_one] at p
        omega
  have e := Nat.pow_le_pow_left (show 256*5^32 ≤ 6^32 by decide) d
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at e
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (by decide))) e

theorem margin (n L a b m : Nat) (small : 8*b ≤ 5*m) (pos : 0 < m)
    (e : a^(32*(n+L+1)) ≤ (n+32*(n+L+1)*L+2) * (4*b^(32*(n+L+1)))) :
    4*a ≤ 3*m := by
  let d := n+L+1
  let t := 32*d
  have p : 0 < d := by unfold d; omega
  have h : (n+32*d*L+2)*4 ≤ 140*d*d := by
    have h1 := Nat.mul_le_mul_left (32*d) (show L ≤ d by unfold d; omega)
    have h2 := Nat.mul_le_mul_right d (show 1 ≤ d from p)
    rw [Nat.one_mul] at h2
    rw [Nat.mul_assoc 32 d d] at h1
    rw [Nat.mul_assoc 140]
    have : n < d := by unfold d; omega
    omega
  have up : (8*a)^t ≤ (140*d*d)*(5*m)^t := by
    rw [Nat.mul_pow]
    refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
    rw [← Nat.mul_assoc (n+32*d*L+2),Nat.mul_left_comm,← Nat.mul_pow]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left small t)
  have strict : (140*d*d)*(5*m)^t < (6*m)^t := by
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (amplification d p) (Nat.pow_pos pos)
  by_cases he : 6*m ≤ 8*a
  · exact False.elim (Nat.not_lt_of_ge (Nat.pow_le_pow_left he t) (Nat.lt_of_le_of_lt up strict))
  · omega

theorem rangeChoice (b D : Nat) (p : 0 < b) (le : b ≤ 2^D) :
    ∃ k ≤ D+1, 2*b ≤ 2^k ∧ 2^k ≤ 4*b := by
  induction D with
  | zero => exact ⟨1,by decide,by simp at le; omega,by omega⟩
  | succ D ih =>
    by_cases h : b ≤ 2^D
    · obtain ⟨k,hk,lo,hi⟩ := ih h
      exact ⟨k,by omega,lo,hi⟩
    · exact ⟨D+1+1,Nat.le_refl _,by rw [Nat.pow_succ 2 (D+1)]; omega,
        by rw [Nat.pow_succ 2 (D+1),Nat.pow_succ]; omega⟩
end MCSP
