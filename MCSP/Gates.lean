import MCSP.Tape
namespace MCSP.Gates
open Streaming

-- A wire is named by its Boolean function. Each cons adds one gate whose
-- operands must already be available. Repeated names allow duplicate gates.
def zero (b : Bool) : Table := fun _ => b
def inp (i : Nat) : Table := fun j => j.testBit i
def inv (f : Table) : Table := fun j => !(f j)
def conj (f g : Table) : Table := fun j => f j && g j
def disj (f g : Table) : Table := fun j => f j || g j

inductive Has (n : Nat) (g : Codes) : Table → Prop
  | const (b : Bool) : Has n g (zero b)
  | input {i} : i < n → Has n g (inp i)
  | wire {f} : f ∈ g → Has n g f

inductive One (n : Nat) (g : Codes) : Table → Prop
  | neg {f} : Has n g f → One n g (inv f)
  | meet {f h} : Has n g f → Has n g h → One n g (conj f h)
  | join {f h} : Has n g f → Has n g h → One n g (disj f h)

inductive Dag (n : Nat) : Codes → Prop
  | empty : Dag n []
  | push {g f} : Dag n g → One n g f → Dag n (f::g)

variable {n : Nat} {g a : Codes} {f : Table}
theorem Has.more (x : Has n g f) (h : g ⊆ a) : Has n a f := by
  cases x with
  | const => exact .const _
  | input e => exact .input e
  | wire e => exact .wire (h e)

theorem Has.push (x : Has n g f) (z : Table) : Has n (z::g) f :=
  x.more (fun _ e => List.mem_cons_of_mem _ e)

theorem One.more (x : One n g f) (h : g ⊆ a) : One n a f := by
  cases x with
  | neg e => exact .neg (e.more h)
  | meet u v => exact .meet (u.more h) (v.more h)
  | join u v => exact .join (u.more h) (v.more h)

theorem Dag.merge (x : Dag n g) (y : Dag n a) : Dag n (g++a) := by
  induction x with
  | empty => exact y
  | push _ e ih => exact .push ih (e.more (List.subset_append_left _ _))

theorem head (n : Nat) (f : Table) (g : Codes) : Has n (f::g) f := .wire (by simp)

def Cost (n k : Nat) (f : Table) := ∃ g : Codes, Dag n g ∧ g.length ≤ k ∧ Has n g f

def lookupGate (op i j : Nat) (xs : Codes) : Option Table := do
  let x ← xs[i]?
  match op with
  | 0 => return conj x (← xs[j]?)
  | 1 => return disj x (← xs[j]?)
  | 2 => if j = 0 then return inv x else none
  | _ => none

def evalAt (x : Nat) (f : Table) := f x

theorem lookupEval (op i j : Nat) (xs : Codes) (x : Nat) :
    (lookupGate op i j xs).map (evalAt x) = gateValue op i j (xs.map (evalAt x)) := by
  unfold lookupGate gateValue
  simp only [List.getElem?_map]
  cases xs[i]? <;> simp
  split
  · cases xs[j]? <;> rfl
  · cases xs[j]? <;> rfl
  · split <;> rfl
  · first | rfl | (split <;> first | contradiction | rfl)

theorem lookupLegal (op i j : Nat) (xs : Codes) (e : lookupGate op i j xs = some f)
    (w : ∀ x ∈ xs, Has n g x) : One n g f := by
  unfold lookupGate at e
  cases hi : xs[i]? <;> simp [hi] at e
  have u := w _ (List.mem_of_getElem? hi)
  split at e
  · cases hj : xs[j]? <;> simp [hj] at e
    rw [← e]; exact .meet u (w _ (List.mem_of_getElem? hj))
  · cases hj : xs[j]? <;> simp [hj] at e
    rw [← e]; exact .join u (w _ (List.mem_of_getElem? hj))
  · split at e
    · cases e; exact .neg u
    · contradiction
  · contradiction

def translate (w out : Nat) (fields : Bits) (xs : Codes) : Nat → Option Table
  | 0 => if zeros fields then xs[out]? else none
  | k+1 => do
    let y ← lookupGate (number (fields.take 2)) (number ((fields.drop 2).take w))
      (number ((fields.drop (2+w)).take w)) xs
    translate w out (fields.drop (2+2*w)) (xs++[y]) k

theorem translates (w out : Nat) (fields : Bits) (xs : Codes) (k x : Nat) :
    (translate w out fields xs k).map (evalAt x) =
    slots w out fields (xs.map (evalAt x)) k := by
  induction k generalizing fields xs with
  | zero => rw [translate,slots,List.getElem?_map]; split <;> rfl
  | succ k ih =>
    rw [translate,slots,← lookupEval]
    cases lookupGate (number (fields.take 2)) (number ((fields.drop 2).take w))
      (number ((fields.drop (2+w)).take w)) xs <;> simp [ih]

theorem translateSize (w out : Nat) (fields : Bits) (xs : Codes) (k : Nat)
    (dg : Dag n g) (ok : ∀ f ∈ xs, Has n g f) (e : translate w out fields xs k = some f) :
    Cost n (g.length+k) f := by
  induction k generalizing g fields xs with
  | zero =>
    rw [translate] at e
    split at e
    · exact ⟨g,dg,Nat.le_refl _,ok _ (List.mem_of_getElem? e)⟩
    · contradiction
  | succ k ih =>
    rw [translate] at e
    cases h : lookupGate (number (fields.take 2)) (number ((fields.drop 2).take w))
        (number ((fields.drop (2+w)).take w)) xs with
    | none => rw [h] at e; contradiction
    | some y =>
      rw [h] at e
      rw [show g.length+(k+1) = (y::g).length+k by rw [List.length_cons]; omega]
      apply ih _ (xs++[y]) (dg.push (lookupLegal _ _ _ _ h ok)) _ e
      intro z hz
      rcases List.mem_append.mp hz with t|t
      · exact (ok z t).push _
      · rw [List.mem_singleton.mp t]; exact head _ _ _

theorem circuitCost (n s : Nat) (c : Bits) : Cost n s (circuit n s c) := by
  let xs := [zero false,zero true] ++ (List.range n).map inp
  have wires : ∀ x ∈ xs, Has n [] x := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · simp at h; rcases h with rfl|rfl <;> exact .const _
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact .input (List.mem_range.mp hi)
  have vals (x : Nat) : xs.map (evalAt x) =
      [false,true] ++ (List.range n).map x.testBit := by
    simp [xs,Function.comp_def,evalAt,zero,inp]
  let w := width n s
  let k := number (c.take w)
  let o := number ((c.drop w).take w)
  let rest := c.drop (2*w)
  have spec (x : Nat) : parse n s c x =
      if c.length = size n s ∧ k ≤ s then (translate w o rest xs k).map (evalAt x) else none := by
    rw [translates,vals]; rfl
  by_cases h : c.length = size n s ∧ k ≤ s
  · cases e : translate w o rest xs k with
    | none =>
      have eq : circuit n s c = zero false := by funext x; simp [circuit,spec,h,e,zero]
      rw [eq]; exact ⟨[],.empty,Nat.zero_le _,.const _⟩
    | some f =>
      have eq : circuit n s c = f := by funext x; simp [circuit,spec,h,e,evalAt]
      rw [eq]
      obtain ⟨a,d,l,m⟩ := translateSize w o rest xs k .empty wires e
      exact ⟨a,d,Nat.le_trans l (by simpa using h.2),m⟩
  · have eq : circuit n s c = zero false := by funext x; simp [circuit,spec,h,zero]
    rw [eq]; exact ⟨[],.empty,Nat.zero_le _,.const _⟩

def threshold (xs : Codes) (k : Nat) : Table :=
  fun i => decide (k ≤ (keep xs i true).length)

theorem thresholdStep (x : Table) (xs : Codes) (k : Nat) :
    threshold (x::xs) (k+1) =
      disj (threshold xs (k+1)) (conj x (threshold xs k)) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  cases h : x i <;> simp [threshold,disj,conj,keep,h] <;> omega

theorem thresholds (x : Table) (xs : Codes) (j : Nat)
    (d : Dag n g) (hx : Has n g x) (old : ∀ k, Has n g (threshold xs k)) :
    ∃ a : Codes, Dag n a ∧ g ⊆ a ∧ a.length ≤ g.length+2*j ∧
      ∀ k ≤ j, Has n a (threshold (x::xs) k) := by
  induction j with
  | zero =>
    refine ⟨g,d,fun _ h => h,by simp,?_⟩
    intro k l
    have e : threshold (x::xs) k = zero true := by
      have : k = 0 := by omega
      funext i; simp [threshold,this,zero]
    rw [e]; exact .const _
  | succ j ih =>
    obtain ⟨a,da,sub,b,all⟩ := ih
    let u := conj x (threshold xs j)
    let v := disj (threshold xs (j+1)) u
    have du : Dag n (u::a) := da.push (.meet (hx.more sub) ((old j).more sub))
    have dv : Dag n (v::u::a) := du.push (.join (((old _).more sub).push _) (head _ _ _))
    refine ⟨_,dv,List.subset_cons_of_subset _ (List.subset_cons_of_subset _ sub),
      by simp only [List.length_cons]; omega,?_⟩
    intro k hk
    by_cases h : k = j+1
    · rw [h,thresholdStep]; exact head _ _ _
    · exact ((all _ (by omega)).push _).push _

theorem rows (xs : Codes) (d : Dag n g) (ok : ∀ x ∈ xs, Has n g x) :
    ∃ a : Codes, Dag n a ∧ g ⊆ a ∧ a.length ≤ g.length+2*xs.length*xs.length ∧
      ∀ k, Has n a (threshold xs k) := by
  induction xs with
  | nil =>
    refine ⟨g,d,fun _ h => h,by simp,fun k => ?_⟩
    have e : threshold [] k = zero (decide (k ≤ 0)) := by funext; rfl
    rw [e]; exact .const _
  | cons x xs ih =>
    obtain ⟨a,da,sub,b,prev⟩ := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
    obtain ⟨w,dw,sub',l,t⟩ := thresholds x xs (xs.length+1) da ((ok x (by simp)).more sub) prev
    refine ⟨w,dw,List.Subset.trans sub sub',?_,?_⟩
    · rw [List.length_cons,Nat.mul_succ (2*(xs.length+1)),Nat.mul_succ 2,Nat.add_mul]
      omega
    · intro k
      by_cases h : k ≤ xs.length+1
      · exact t k h
      · have eq : threshold (x::xs) k = zero false := by
          funext i
          have p : (keep (x::xs) i true).length ≤ xs.length+1 := List.length_filter_le _ _
          simp [threshold,zero,show ¬ k ≤ (keep (x::xs) i true).length by omega]
        rw [eq]; exact .const _

theorem collect (n s : Nat) (cs : List Bits) :
    ∃ a : Codes, Dag n a ∧ a.length ≤ cs.length*s ∧
      ∀ f ∈ cs.map (circuit n s), Has n a f := by
  induction cs with
  | nil => exact ⟨[],.empty,Nat.zero_le _,by simp⟩
  | cons c cs ih =>
    obtain ⟨a,d,l,u⟩ := ih
    obtain ⟨b,e,k,h⟩ := circuitCost n s c
    refine ⟨a++b,d.merge e,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
    · intro f hf
      rw [List.map_cons] at hf
      rcases List.mem_cons.mp hf with ef|m
      · subst f; exact h.more (List.subset_append_right _ _)
      · exact (u f m).more (List.subset_append_left _ _)

def panelPrice (n s : Nat) := K n*s + 2*K n*K n

theorem panelCost (n s : Nat) (x : Bits) : Cost n (panelPrice n s) (predAt n s x) := by
  let cs := chunks (size n s) x (K n)
  let xs := cs.map (circuit n s)
  obtain ⟨a,d,l,u⟩ := collect n s cs
  obtain ⟨w,dw,_,b,all⟩ := rows xs d u
  have eq : predAt n s x = threshold xs ((xs.length+1)/2) := by
    funext i
    change vote xs i = _
    have e := splitCount xs i
    apply Bool.eq_iff_iff.mpr
    simp [vote,threshold]; omega
  rw [eq]
  have c : cs.length = K n := chunkCount _ _ _
  have e : xs.length = K n := by simp [xs,c]
  rw [c] at l; rw [e] at b
  exact ⟨w,dw,by unfold panelPrice; omega,all _⟩

def equalBits : Nat → Nat → Nat → Table
  | 0,_,_ => zero true
  | d+1,a,v => conj (equalBits d (a+1) (v/2))
      (if v%2=1 then inp a else inv (inp a))

def belowBits : Nat → Nat → Nat → Table
  | 0,_,_ => zero false
  | d+1,a,v => disj (belowBits d (a+1) (v/2))
      (conj (equalBits d (a+1) (v/2)) (if v%2=1 then inv (inp a) else zero false))

theorem compareSpec (d a v j : Nat) (hv : v < 2^d) (hj : j >>> a < 2^d) :
    (equalBits d a v j = true ↔ j >>> a = v) ∧ (belowBits d a v j = true ↔ j >>> a < v) := by
  induction d generalizing a v with
  | zero =>
    rw [Nat.pow_zero] at hv hj
    simp [equalBits,belowBits,zero]; generalize j >>> a = q at *; omega
  | succ d ih =>
    rw [Nat.pow_succ] at hv hj
    have h : j >>> (a+1) = (j >>> a)/2 := by
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.pow_succ]
    have bit : inp a j = decide ((j >>> a)%2 = 1) := by
      rw [← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]; rfl
    obtain ⟨e,l⟩ := ih (a+1) (v/2) (by omega) (by rw [h]; omega)
    rw [h] at e l
    generalize j >>> a = q at bit e l hj ⊢
    by_cases u : v%2 = 1 <;>
      simp [equalBits,belowBits,conj,disj,inv,zero,u,bit,e,l,Bool.not_eq_true'] <;> omega

theorem comparator (d a v : Nat) (room : a+d ≤ n) :
    ∃ g : Codes, Dag n g ∧ g.length ≤ 4*d ∧ Has n g (equalBits d a v) ∧
      Has n g (belowBits d a v) := by
  induction d generalizing a v with
  | zero => exact ⟨[],.empty,Nat.zero_le _,.const _,.const _⟩
  | succ d ih =>
    obtain ⟨g,dg,l,eq,lt⟩ := ih (a+1) (v/2) (by omega)
    have b : Has n g (inp a) := .input (by omega)
    have neg := dg.push (One.neg b)
    let h := inv (inp a)::g
    have matchBit : Has n h (if v%2=1 then inp a else inv (inp a)) := by
      split
      · exact b.push _
      · exact head _ _ _
    have lessBit : Has n h (if v%2=1 then inv (inp a) else zero false) := by
      split
      · exact head _ _ _
      · exact .const _
    have p := neg.push (One.meet (eq.push _) matchBit)
    have q := p.push (One.meet ((eq.push _).push _) (lessBit.push _))
    have r := q.push (One.join (((lt.push _).push _).push _) (head _ _ _))
    exact ⟨_,r,by simp only [List.length_cons]; omega,((head _ _ _).push _).push _,head _ _ _⟩

def mux (c x y : Table) := disj (conj c x) (conj (inv c) y)

theorem muxEval (c x y : Table) (i : Nat) :
    mux c x y i = if c i then x i else y i := by
  cases e : c i <;> simp [mux,disj,conj,inv,e]

theorem selectGate (d : Dag n g) (c x y : Table) (hc : Has n g c)
    (hx : Has n g x) (hy : Has n g y) :
    ∃ a : Codes, Dag n a ∧ g ⊆ a ∧ a.length = g.length+4 ∧ Has n a (mux c x y) := by
  have p := d.push (One.neg hc)
  have q := p.push (One.meet (hc.push _) (hx.push _))
  have r := q.push (One.meet ((head _ _ _).push _) ((hy.push _).push _))
  have t := r.push (One.join ((head _ _ _).push _) (head _ _ _))
  exact ⟨_,t,fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))),rfl,head _ _ _⟩

def decoder (n s : Nat) : History → Bits → Table
  | [], x => predAt n s x
  | (i,b,y)::hs, x =>
    mux (belowBits n 0 i) (decoder n s hs y) (mux (equalBits n 0 i) (zero b) (predAt n s x))

theorem decodeEq (n s : Nat) (hs : History) (x : Bits) (j : Nat)
    (ok : before (2^n) hs) (hj : j < 2^n) :
    decoder n s hs x j = read n s hs x j := by
  induction hs generalizing x with
  | nil => rfl
  | cons t hs ih =>
    rcases t with ⟨i,b,y⟩
    obtain ⟨e,l⟩ := compareSpec n 0 i j (ok (i,b,y) (by simp)) (by simpa)
    simp only [Nat.shiftRight_zero] at e l
    rw [decoder,muxEval,muxEval,Streaming.read,ih _ (fun u hu => ok u (List.mem_cons_of_mem _ hu))]
    simp [e,l,zero]

def gateBound (n s cuts : Nat) := panelPrice n s + cuts*(panelPrice n s + 4*n+8)

theorem decoderCost (n s : Nat) (hs : History) (x : Bits) :
    Cost n (gateBound n s hs.length) (decoder n s hs x) := by
  induction hs generalizing x with
  | nil => simpa [gateBound,decoder] using panelCost n s x
  | cons t hs ih =>
    rcases t with ⟨i,b,y⟩
    obtain ⟨a,d,l,u⟩ := ih y
    obtain ⟨w,dw,lw,hx⟩ := panelCost n s x
    obtain ⟨g,dg,lg,e,lt⟩ := comparator n 0 i (show 0+n ≤ n by omega)
    have all := (d.merge dw).merge dg
    have older : Has n ((a++w)++g) (decoder n s hs y) :=
      (u.more (List.subset_append_left _ _)).more (List.subset_append_left _ _)
    have activeW : Has n ((a++w)++g) (predAt n s x) :=
      (hx.more (List.subset_append_right _ _)).more (List.subset_append_left _ _)
    obtain ⟨p,dp,sub,len,h⟩ := selectGate all _ _ _
      (e.more (List.subset_append_right _ _)) (.const b) activeW
    obtain ⟨q,dq,_,len',out⟩ := selectGate dp _ _ _
      ((lt.more (List.subset_append_right _ _)).more sub) (older.more sub) h
    refine ⟨q,dq,?_,out⟩
    rw [List.length_append,List.length_append] at len
    unfold gateBound at *
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem randomAccess (n s : Nat) (hs : History) (x : Bits)
    (h : validHistory n s (3*size n s) hs) :
    ∃ f, Cost n (gateBound n s (3*size n s)) f ∧
      ∀ j < 2^n, f j = read n s hs x j := by
  obtain ⟨g,d,l,u⟩ := decoderCost n s hs x
  have hl : hs.length ≤ 3*size n s := by simpa [errors] using h.1.1
  have lt : before (2^n) hs := fun e he => h.1.2 (e.1,e.2.1) (List.mem_map_of_mem he)
  exact ⟨_,⟨g,d,Nat.le_trans l (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _),u⟩,
    fun j hj => decodeEq n s hs x j lt hj⟩

#print axioms randomAccess
end MCSP.Gates
