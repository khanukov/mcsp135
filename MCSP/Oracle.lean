import MCSP.Hash
namespace MCSP

def powerSet (vs : List Bits) : Nat → List Bits
  | 0 => [[]]
  | t+1 => vs.flatMap fun x => (powerSet vs t).map (x ++ ·)

theorem powerSize (vs : List Bits) (t : Nat) : (powerSet vs t).length = vs.length^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [powerSet,Nat.pow_succ,← ih]
    generalize powerSet vs t = xs
    clear ih
    induction vs with
    | nil => simp
    | cons v vs h =>
      rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,Nat.mul_succ,
        Nat.add_comm]

theorem powerWidth (vs : List Bits) (t L : Nat) (widths : ∀ v ∈ vs, v.length = L) :
    ∀ x ∈ powerSet vs t, x.length = t*L := by
  induction t with
  | zero => simp [powerSet]
  | succ t ih =>
    intro x hx
    obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    rw [List.length_append,widths v hv,ih y hy,Nat.succ_mul,Nat.add_comm]

theorem powerDistinct (vs : List Bits) (t L : Nat) (widths : ∀ v ∈ vs, v.length = L)
    (nd : vs.Nodup) : (powerSet vs t).Nodup := by
  induction t with
  | zero => simp [powerSet]
  | succ t ih =>
    rw [powerSet,List.Nodup,List.pairwise_flatMap]
    constructor
    · intro v _
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (List.append_cancel_left eq)) ih
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt x hx y hy eq
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      have e := congrArg (List.take L) eq
      have f (v : Bits) (hv : v ∈ vs) (u : Bits) : (v++u).take L = v := by
        rw [← widths v hv,List.take_left]
      rw [f _ (List.getElem_mem hi),f _ (List.getElem_mem hj)] at e
      exact List.pairwise_iff_getElem.mp nd i j hi hj lt e

def badCodes (ev : Bits → Table) (vs : List Bits) (a : Codes) (i : Nat) :=
  vs.filter (fun c => ev c i != vote a i)

theorem badCount (ev : Bits → Table) (vs : List Bits) (a : Codes) (i : Nat) (b : Bool)
    (e : vote a i ≠ b) :
    (badCodes ev vs a i).length = (keep (vs.map ev) i b).length := by
  rw [keep,List.filter_map,List.length_map]
  unfold badCodes
  congr 2
  funext c
  simp only [Function.comp_apply]
  cases h : vote a i <;> cases b <;> cases ev c i <;> simp_all

def tDim (n L : Nat) := 32*(n+L+1)
def fam (ev : Bits → Table) (vs : List Bits) (a : Codes) (n L : Nat) :=
  (List.range (2^n)).map fun i => powerSet (badCodes ev vs a i) (tDim n L)

def feasible (ev : Bits → Table) (vs : List Bits) (n L k : Nat) (a : Codes) :=
  a ∈ tuples (vs.map ev) (K n) ∧
  certificate (tDim n L * L) k (n+tDim n L*L+2) (fam ev vs a n L)

theorem available (ev : Bits → Table) (vs : List Bits) (n L : Nat)
    (widths : ∀ v ∈ vs, v.length = L) (pos : 0 < vs.length) (limit : vs.length ≤ 2^L)
    (two : 2 ≤ vs.length) :
    ∃ k ≤ tDim n L*L+1, 2^k ≤ 4*(5*vs.length/8)^tDim n L ∧ ∃ a, feasible ev vs n L k a := by
  obtain ⟨a,ha,sub,ok⟩ := shortMajority (vs.map ev) (by simpa) n
  let b := 5*vs.length/8
  let t := tDim n L
  have p : 0 < b := by unfold b; omega
  have bound : b^t ≤ 2^(t*L) := by
    rw [Nat.mul_comm t L,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by unfold b; omega) t
  obtain ⟨k,lim,cap,hi⟩ := rangeChoice _ _ (Nat.pow_pos p) bound
  refine ⟨k,lim,hi,a,(memTuples _ _ _).mpr ⟨ha,sub⟩,completeCert _ _ _ _ _ ?_ cap ?_⟩
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    constructor
    · rw [powerSize]
      apply Nat.pow_le_pow_left
      have e : vote a i ≠ !(vote a i) := by cases vote a i <;> decide
      have h := ok i (List.mem_range.mp hi) _ e
      rw [List.length_map] at h
      rw [badCount ev vs a i _ e]
      unfold b
      omega
    · exact powerWidth _ _ _ (fun c hc => widths c (List.mem_filter.mp hc).1)
  · rw [fam,List.length_map,List.length_range]
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) ?_
    rw [← Nat.pow_add]
    change 2^(n+t*L) < 2^(n+t*L+2)
    rw [Nat.pow_add _ _ 2]
    have h : 0 < 2^(n+t*L) := Nat.pow_pos (by decide)
    omega

theorem leastGood (ev : Bits → Table) (vs : List Bits) (n L k : Nat) (a : Codes)
    (widths : ∀ v ∈ vs, v.length = L) (nd : vs.Nodup) (limit : vs.length ≤ 2^L)
    (two : 2 ≤ vs.length) (cert : feasible ev vs n L k a)
    (least : ∀ j ≤ tDim n L*L+1, ∀ u, feasible ev vs n L j u → k ≤ j)
    (i : Nat) (hi : i < 2^n) (b : Bool) (wrong : vote a i ≠ b) :
    4*(keep (vs.map ev) i b).length ≤ 3*vs.length := by
  obtain ⟨j,hj,upper,u,hu⟩ := available ev vs n L widths (by omega) limit two
  have le := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (least j hj u hu)) upper
  have hw : ∀ v ∈ badCodes ev vs a i, v.length = L :=
    fun v hv => widths v (List.mem_filter.mp hv).1
  have nd' := powerDistinct _ (tDim n L) L hw (List.Nodup.sublist List.filter_sublist nd)
  have bound := soundCert _ _ _ _ cert.2 _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩) nd'
  rw [powerSize,badCount ev vs a i b wrong] at bound
  exact margin n L _ (5*vs.length/8) _ (by omega) (by omega)
    (Nat.le_trans bound (Nat.mul_le_mul_left _ le))

theorem hasLeast (P : Nat → Prop) (B : Nat) (h : ∃ k ≤ B, P k) :
    ∃ k ≤ B, P k ∧ ∀ j ≤ B, P j → k ≤ j := by
  induction B with
  | zero =>
    obtain ⟨k,hk,h⟩ := h
    exact ⟨k,hk,h,by omega⟩
  | succ B ih =>
    by_cases e : ∃ k ≤ B, P k
    · obtain ⟨k,hk,p,l⟩ := ih e
      refine ⟨k,by omega,p,fun j hj pj => ?_⟩
      by_cases u : j ≤ B
      · exact l _ u pj
      · omega
    · obtain ⟨k,hk,p⟩ := h
      exact ⟨k,hk,p,fun j _ pj => by
        have : ¬ j ≤ B := fun hj => e ⟨j,hj,pj⟩
        omega⟩

theorem certifiedMajority (ev : Bits → Table) (vs : List Bits) (n L : Nat)
    (widths : ∀ v ∈ vs, v.length = L) (nd : vs.Nodup) (limit : vs.length ≤ 2^L)
    (two : 2 ≤ vs.length) :
    ∃ k ≤ tDim n L*L+1, ∃ a, feasible ev vs n L k a ∧
      ∀ i < 2^n, ∀ b, vote a i ≠ b → 4*(keep (vs.map ev) i b).length ≤ 3*vs.length := by
  obtain ⟨j,hj,_,hj'⟩ := available ev vs n L widths (by omega) limit two
  obtain ⟨k,hk,⟨a,ha⟩,least⟩ := hasLeast (fun j => ∃ a, feasible ev vs n L j a) _
    ⟨j,hj,hj'⟩
  exact ⟨k,hk,a,ha,leastGood ev vs n L k a widths nd limit two ha
    (fun j h u hu => least j h ⟨u,hu⟩)⟩
end MCSP
