import MCSP.Integrated
namespace MCSP.Gates
open Binary Streaming

def field (w i : Nat) := (encodeNat w i).reverse

theorem reversed (x : Bits) : number x.reverse = decodeNat x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,decodeNat,← ih]
    simp only [number,List.foldl_append,List.foldl_cons,List.foldl_nil]
    omega

theorem fieldRead (w i : Nat) (h : i < 2^w) (tail : Bits) :
    number ((field w i ++ tail).take w) = i ∧
      (field w i ++ tail).drop w = tail := by
  have l : (field w i).length = w := by simp [field,natWidth]
  have a := List.take_left (l₁ := field w i) (l₂ := tail)
  have b := List.drop_left (l₁ := field w i) (l₂ := tail)
  rw [l] at a b
  rw [a]
  exact ⟨(reversed _).trans (natRound _ _ h),b⟩

def wires (n : Nat) (g : Codes) :=
  ([zero false,zero true] ++ (List.range n).map inp) ++ g.reverse

theorem widthRoom (n s : Nat) : n+s+1 < 2^width n s := Nat.lt_log2_self

variable {n s : Nat} {f : Table} {g : Codes}

theorem position (h : Has n g f) (l : g.length ≤ s) :
    ∃ i < 2^width n s, (wires n g)[i]? = some f := by
  have mem : f ∈ wires n g := by
    cases h with
    | const b => cases b <;> simp [wires]
    | wire h => simp [wires,h]
    | input v =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_range.mpr v)))
  obtain ⟨i,a⟩ := List.mem_iff_getElem?.mp mem
  have b := (List.getElem?_eq_some_iff.mp a).choose
  have e := widthRoom n s
  simp only [wires,List.length_append,List.length_cons,List.length_nil,List.length_map,
    List.length_range,List.length_reverse] at b
  exact ⟨i,by omega,a⟩

theorem locate (h : One n g f) (l : g.length ≤ s) :
    ∃ op i j, op < 2^2 ∧ i < 2^width n s ∧ j < 2^width n s ∧
      lookupGate op i j (wires n g) = some f := by
  cases h with
  | neg x =>
    obtain ⟨i,a,u⟩ := position x l
    exact ⟨2,i,0,by decide,a,Nat.pow_pos (by decide),by simp [lookupGate,u]⟩
  | meet x y =>
    obtain ⟨i,a,u⟩ := position x l
    obtain ⟨j,b,v⟩ := position y l
    exact ⟨0,i,j,by decide,a,b,by simp [lookupGate,u,v]⟩
  | join x y =>
    obtain ⟨i,a,u⟩ := position x l
    obtain ⟨j,b,v⟩ := position y l
    exact ⟨1,i,j,by decide,a,b,by simp [lookupGate,u,v]⟩

theorem serializeDag (h : Dag n g) (l : g.length ≤ s) :
    let w := width n s
    ∃ body : Bits, body.length = g.length*(2+2*w) ∧
      ∀ out tail k, translate w out (body++tail) (wires n []) (g.length+k) =
        translate w out tail (wires n g) k := by
  let w := width n s
  induction h with
  | empty => exact ⟨[],by simp,by intros; simp⟩
  | @push g f d v ih =>
    have le : g.length ≤ s := by rw [List.length_cons] at l; omega
    obtain ⟨body,b,ih⟩ := ih le
    obtain ⟨op,i,j,a,m,r,p⟩ := locate v le
    refine ⟨body ++ (field 2 op ++ (field w i ++ field w j)),?_,?_⟩
    · simp only [List.length_append,field,List.length_reverse,natWidth,b,
        List.length_cons,Nat.succ_mul,w]; omega
    intro out tail k
    rw [List.length_cons, Nat.add_assoc, Nat.add_comm 1 k, List.append_assoc,ih,
      List.append_assoc,List.append_assoc]
    obtain ⟨o1,o2⟩ := fieldRead 2 op a (field w i ++ (field w j ++ tail))
    obtain ⟨i1,i2⟩ := fieldRead w i m (field w j ++ tail)
    obtain ⟨j1,j2⟩ := fieldRead w j r tail
    change translate w _ _ _ _ = translate w _ _ _ _
    rw [translate, o1, o2, i1,show 2+2*w = 2+w+w by omega,← List.drop_drop,
      ← List.drop_drop,o2,i2,j1,← List.drop_drop,o2,i2,j2,p]
    simp [wires]

theorem serialize (h : Cost n s f) :
    ∃ c : Bits, c.length = size n s ∧ valid n s c = true ∧
      ∀ x, parse n s c x = some (f x) := by
  obtain ⟨g,d,l,v⟩ := h
  let w := width n s
  obtain ⟨body,b,t⟩ := serializeDag d l
  obtain ⟨i,u,j⟩ := position v l
  have room : g.length < 2^w := by have := widthRoom n s; unfold w; omega
  let pad := List.replicate ((s-g.length)*(2+2*w)) false
  let c := field w g.length ++ (field w i ++ (body ++ pad))
  have len : c.length = size n s := by
    simp only [c,field,pad,List.length_append,List.length_reverse,natWidth,b,
      List.length_replicate,size,w]
    rw [Nat.sub_mul]; have := Nat.mul_le_mul_right (2+2*width n s) l; omega
  have good (x : Nat) : parse n s c x = some (f x) := by
    obtain ⟨a,e⟩ := fieldRead w g.length room (field w i ++ (body ++ pad))
    obtain ⟨a',e'⟩ := fieldRead w i u (body ++ pad)
    have eq := t i pad 0
    have z : zeros pad = true := by simp [zeros,pad]
    rw [Nat.add_zero,translate,z,if_pos rfl,j] at eq
    have bq := translates w i (body++pad) (wires n []) g.length x
    rw [eq] at bq
    have vals : (wires n []).map (evalAt x) = [false,true] ++ (List.range n).map x.testBit := by
      simp [wires,Function.comp_def,evalAt,zero,inp]
    rw [vals] at bq
    unfold parse
    change (if c.length = size n s ∧ number (c.take w) ≤ s then
      slots w (number ((c.drop w).take w)) (c.drop (2*w))
        ([false,true] ++ (List.range n).map x.testBit) (number (c.take w)) else none) = _
    rw [if_pos ⟨len,by rw [show number (c.take w) = _ from a]; exact l⟩,
        show 2*w=w+w by omega,← List.drop_drop]
    unfold c
    rw [a,e,a',e',← bq]
    rfl
  exact ⟨c,len,by simp [valid,good],good⟩

theorem encodedDecoder (n s : Nat) (h : History) (x : Bits)
    (ok : validHistory n s (3*size n s) h) :
    let g := gateBound n s (3*size n s)
    ∃ c : Bits, c.length = size n g ∧ valid n g c = true ∧
      ∀ i < 2^n, parse n g c i = some (Streaming.read n s h x i) := by
  obtain ⟨f,k,e⟩ := randomAccess n s h x ok
  obtain ⟨c,l,v,p⟩ := serialize k
  exact ⟨c,l,v,fun i hi => by rw [p,e i hi]⟩

#print axioms encodedDecoder
end MCSP.Gates
namespace MCSP.Growth

theorem decoderLength : Poly (fun n s => size n (Gates.gateBound n s (3*size n s))) := by
  let g := fun n s => Gates.gateBound n s (3*size n s)
  have t : Poly g := by
    obtain ⟨d,h⟩ := polyEnvelope
    refine ⟨d,fun n s => Nat.le_trans ?_ (h n s)⟩
    unfold g envelope
    omega
  have w : Poly (fun n s => width n (g n s)) := add (log (add (add left t) (const 1))) (const 1)
  exact add (mul (const 2) w) (mul t (add (const 2) (mul (const 2) w)))

end MCSP.Growth
