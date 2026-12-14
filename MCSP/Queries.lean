import MCSP.Oracle
namespace MCSP

-- A binary decision tree records exactly where the program calls its oracle.
inductive Program (Q A : Type) where
  | done (a : A)
  | ask (q : Q) (next : Bool → Program Q A)

namespace Program
variable {Q A B : Type}
def runQ (o : Q → Bool) : Program Q A → A
  | done a => a
  | ask q f => runQ o (f (o q))
def calls (o : Q → Bool) : Program Q A → Nat
  | done _ => 0
  | ask q f => calls o (f (o q)) + 1
def chain (p : Program Q A) (f : A → Program Q B) : Program Q B :=
  match p with
  | done a => f a
  | ask q g => ask q (fun b => chain (g b) f)

theorem chainRun (o : Q → Bool) (p : Program Q A) (f : A → Program Q B) :
    runQ o (chain p f) = runQ o (f (runQ o p)) := by
  induction p with
  | done => rfl
  | ask q g ih => exact ih (o q)

theorem chainCalls (o : Q → Bool) (p : Program Q A) (f : A → Program Q B) :
    calls o (chain p f) = calls o p + calls o (f (runQ o p)) := by
  induction p with
  | done a => simp [chain,calls,runQ]
  | ask q g ih => rw [chain,calls,ih,calls,runQ]; omega

def recover (query : Bits → Q) (p : Bits) : Nat → Program Q Bits
  | 0 => done p
  | k+1 => ask (query (p ++ [false])) (fun b => recover query (p ++ [!b]) k)

theorem recoverCalls (o : Q → Bool) (query : Bits → Q) (p : Bits) (k : Nat) :
    calls o (recover query p k) = k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [recover,calls,ih]

def extendsTo (P : Bits → Prop) (p : Bits) (k : Nat) :=
  ∃ u : Bits, u.length = k ∧ P (p++u)

theorem recoverSpec (o : Q → Bool) (query : Bits → Q) (P : Bits → Prop)
    (p : Bits) (k : Nat) (ok : extendsTo P p k)
    (oracle : ∀ s j, s.length + j = p.length + k → (o (query s) = true ↔ extendsTo P s j)) :
    P (runQ o (recover query p k)) := by
  induction k generalizing p with
  | zero =>
    obtain ⟨u,l,h⟩ := ok
    simp at l
    subst u
    simpa using h
  | succ k ih =>
    rw [recover,runQ]
    apply ih
    · cases h : o (query (p++[false])) with
      | true => exact (oracle _ k (by simp; omega)).mp h
      | false =>
        obtain ⟨u,l,hp⟩ := ok
        cases u with
        | nil => contradiction
        | cons b u =>
          simp at l
          cases b with
          | false =>
            have t := (oracle (p++[false]) k (by simp; omega)).mpr
              ⟨u,l,by simpa using hp⟩
            rw [h] at t; contradiction
          | true => exact ⟨u,l,by simpa using hp⟩
    · intro s j e
      apply oracle
      simp at e
      omega

def bisect (query : Nat → Q) (lo hi : Nat) : Nat → Program Q Nat
  | 0 => done lo
  | r+1 =>
    let mid := (lo+hi)/2
    ask (query mid) (fun b => if b then bisect query lo mid r else bisect query (mid+1) hi r)

theorem bisectSpec (o : Q → Bool) (query : Nat → Q) (target : Nat)
    (oracle : ∀ i, o (query i) = true ↔ target ≤ i)
    (lo hi r : Nat) (left : lo ≤ target) (right : target ≤ hi) (space : hi < lo + 2^r) :
    runQ o (bisect query lo hi r) = target ∧ calls o (bisect query lo hi r) = r := by
  induction r generalizing lo hi with
  | zero => simp [bisect,runQ,calls]; rw [Nat.pow_zero] at space; omega
  | succ r ih =>
    rw [Nat.pow_succ] at space
    simp only [bisect,runQ,calls]
    split
    · rename_i h
      have m := (oracle _).mp h
      obtain ⟨eq,c⟩ := ih lo ((lo+hi)/2) left m (by omega)
      exact ⟨eq,by omega⟩
    · rename_i h
      have m := mt (oracle _).mpr h
      obtain ⟨eq,c⟩ := ih ((lo+hi)/2+1) hi (by omega) right (by omega)
      exact ⟨eq,by omega⟩
end Program

def chunks (L : Nat) (x : Bits) : Nat → List Bits
  | 0 => []
  | k+1 => x.take L :: chunks L (x.drop L) k

theorem unpack (L : Nat) (u : List Bits) (w : ∀ c ∈ u, c.length = L) :
    chunks L u.flatten u.length = u ∧ u.flatten.length = u.length*L := by
  induction u with
  | nil => simp [chunks]
  | cons c cs ih =>
    have l := w c (by simp)
    obtain ⟨e,h⟩ := ih (fun d hd => w d (List.mem_cons_of_mem _ hd))
    rw [List.length_cons,List.flatten_cons,chunks,show (c++cs.flatten).take L = c by
      rw [← l,List.take_left],show (c++cs.flatten).drop L = cs.flatten by rw [← l,List.drop_left],
      e,List.length_append,l,h,Nat.succ_mul,Nat.add_comm]
    exact ⟨rfl,rfl⟩

theorem liftCodes (ev : Bits → Table) (vs : List Bits) (a : Codes)
    (sub : ∀ f ∈ a, f ∈ vs.map ev) :
    ∃ u : List Bits, u.map ev = a ∧ ∀ c ∈ u, c ∈ vs := by
  induction a with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons f a ih =>
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (sub f (by simp))
    obtain ⟨u,hu,s⟩ := ih (fun g hg => sub g (List.mem_cons_of_mem _ hg))
    refine ⟨c::u,by simp [hu],?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with e|e
    · exact e.symm ▸ hc
    · exact s _ e

theorem singleVote (f : Table) (a : Codes) (n : Nat) (h : a ∈ tuples [f] (K n)) (i : Nat) :
    vote a i = f i := by
  obtain ⟨len,sub⟩ := (memTuples _ _ _).mp h
  have z : keep a i (!(f i)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    have e := List.mem_singleton.mp (sub g hg)
    rw [e]; cases f i <;> decide
  have l := splitCount a i
  unfold K at len
  cases e : f i <;> simp [e] at z <;> simp [vote,z] at l ⊢ <;> try omega
  intro u; rw [u,List.length_nil] at l; omega

theorem nonemptyFeasible (ev : Bits → Table) (vs : List Bits) (n L : Nat)
    (w : ∀ c ∈ vs, c.length = L) (size : vs.length ≤ 2^L) (pos : 0 < vs.length) :
    ∃ j ≤ tDim n L*L+1, ∃ a, feasible ev vs n L j a := by
  by_cases two : 2 ≤ vs.length
  · obtain ⟨j,hj,_,h⟩ := available ev vs n L w pos size two
    exact ⟨j,hj,h⟩
  cases vs with
  | nil => contradiction
  | cons c cs =>
    have e : cs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at two; omega)
    subst cs
    let a := select n [ev c]
    have ha : a ∈ tuples [ev c] (K n) := (selected n [ev c] (by simp)).1
    refine ⟨0,Nat.zero_le _,a,ha,completeCert _ _ _ 0 _ ?_ (by decide) ?_⟩
    · intro vs hv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
      have e : badCodes ev [c] a i = [] := by simp [badCodes,singleVote _ _ _ ha]
      rw [e,powerSize]
      exact ⟨by simp [tDim,Nat.zero_pow],powerWidth _ _ _ (by simp)⟩
    · rw [Nat.mul_zero]; exact Nat.pow_pos (by decide)

theorem generalLeast (ev : Bits → Table) (vs : List Bits) (n L k : Nat) (a : Codes)
    (w : ∀ c ∈ vs, c.length = L) (nd : vs.Nodup) (size : vs.length ≤ 2^L)
    (pos : 0 < vs.length) (h : feasible ev vs n L k a)
    (least : ∀ j ≤ tDim n L*L+1, ∀ u, feasible ev vs n L j u → k ≤ j)
    (i : Nat) (hi : i < 2^n) (b : Bool) (wrong : vote a i ≠ b) :
    4*(keep (vs.map ev) i b).length ≤ 3*vs.length := by
  by_cases two : 2 ≤ vs.length
  · exact leastGood ev vs n L k a w nd size two h least i hi b wrong
  cases vs with
  | nil => contradiction
  | cons c cs =>
    have e : cs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at two; omega)
    subst cs
    rw [singleVote (ev c) a n h.1] at wrong
    simp [keep,wrong]
structure Instance where
  n : Nat
  L : Nat
  vs : List Bits
  ev : Bits → Table

namespace Instance
open Program
variable (I : Instance)
def limit := tDim I.n I.L*I.L+1
def widthQ := K I.n * I.L
def candidate (x : Bits) := (chunks I.L x (K I.n)).map I.ev
def witness (k : Nat) (x : Bits) :=
  x.length = I.widthQ ∧ (∀ c ∈ chunks I.L x (K I.n), c ∈ I.vs) ∧
    feasible I.ev I.vs I.n I.L k (I.candidate x)

theorem pack (w : ∀ c ∈ I.vs, c.length = I.L) (k : Nat) (a : Codes)
    (ok : feasible I.ev I.vs I.n I.L k a) : ∃ x, I.witness k x := by
  obtain ⟨len,sub⟩ := (memTuples _ _ _).mp ok.1
  obtain ⟨u,hu,s⟩ := liftCodes I.ev I.vs a sub
  have l : u.length = K I.n := by rw [← hu,List.length_map] at len; exact len
  obtain ⟨e,h⟩ := unpack I.L u (fun c hc => w c (s c hc))
  rw [l] at e h
  exact ⟨u.flatten,h,by rw [e]; exact s,by unfold candidate; rw [e,hu]; exact ok⟩

inductive Query where
  | below (j : Nat)
  | prefixQ (k : Nat) (p : Bits)

def meaning : Query → Prop
  | .below j => ∃ k ≤ j, ∃ x, I.witness k x
  | .prefixQ k p => ∃ z, I.witness k (p++z)

-- Truth semantics only. The executable query tree below never evaluates this definition.
noncomputable def truth (q : Query) : Bool := by
  classical
  exact decide (I.meaning q)

theorem truthIff (q : Query) : I.truth q = true ↔ I.meaning q := by
  classical
  simp [truth]

def program (r : Nat) : Program Query Bits :=
  chain (bisect Query.below 0 I.limit r) (fun k => recover (Query.prefixQ k) [] I.widthQ)

theorem programSpec (w : ∀ v ∈ I.vs, v.length = I.L) (nd : I.vs.Nodup)
    (size : I.vs.length ≤ 2^I.L) (pos : 0 < I.vs.length)
    (r : Nat) (space : I.limit < 2^r) :
    calls I.truth (I.program r) = r + I.widthQ ∧
    ∃ k ≤ I.limit, I.witness k (runQ I.truth (I.program r)) ∧
      ∀ i < 2^I.n, ∀ b, vote (I.candidate (runQ I.truth (I.program r))) i ≠ b →
        4*(keep (I.vs.map I.ev) i b).length ≤ 3*I.vs.length := by
  obtain ⟨j,hj,a,h⟩ := nonemptyFeasible I.ev I.vs I.n I.L w size pos
  obtain ⟨k,hk,⟨x,hx⟩,least⟩ := hasLeast (fun j => ∃ x, I.witness j x) I.limit
    ⟨j,hj,I.pack w j a h⟩
  have oracle : ∀ i, I.truth (.below i) = true ↔ k ≤ i := by
    intro i
    rw [truthIff,meaning]
    constructor
    · rintro ⟨u,hu,y,hy⟩
      by_cases e : u ≤ I.limit
      · exact Nat.le_trans (least u e ⟨y,hy⟩) hu
      · omega
    · exact fun le => ⟨k,le,x,hx⟩
  obtain ⟨eq,c⟩ := bisectSpec I.truth Query.below k oracle 0 I.limit r (Nat.zero_le _) hk
    (by simpa using space)
  unfold program
  rw [chainCalls,chainRun,eq,c,recoverCalls]
  have got : I.witness k (runQ I.truth (recover (Query.prefixQ k) [] I.widthQ)) := by
    apply recoverSpec I.truth (Query.prefixQ k) (I.witness k)
    · exact ⟨x,hx.1,hx⟩
    · intro s j len
      rw [truthIff,meaning]
      constructor
      · rintro ⟨z,hz⟩
        have l := hz.1
        simp at len l
        exact ⟨z,by omega,hz⟩
      · rintro ⟨z,_,hz⟩
        exact ⟨z,hz⟩
  exact ⟨rfl,k,hk,got,generalLeast I.ev I.vs I.n I.L k _ w nd size pos got.2.2
    (fun j h u hu => least j h (I.pack w j u hu))⟩
end Instance
end MCSP
