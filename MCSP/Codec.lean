import MCSP.Online
namespace MCSP.Binary
open Streaming

-- Total parsers permit arbitrary filler after the payload.
structure Format (α : Type) where
  cap : Nat
  ok : α → Prop
  put : α → Bits
  get : Bits → α × Bits
  reads : ∀ x rest, ok x → get (put x ++ rest) = (x,rest)
  short : ∀ x, ok x → (put x).length ≤ cap
  sound : ∀ z, ok (get z).1

variable {α β : Type}
def bit : Format Bool where
  cap := 1
  ok := fun _ => True
  put b := [b]
  get z := (z.headD false,z.drop 1)
  reads := by intros; rfl
  short := by intros; exact Nat.le_refl _
  sound := by intros; trivial

def both (a : Format α) (b : Format β) : Format (α × β) where
  cap := a.cap + b.cap
  ok x := a.ok x.1 ∧ b.ok x.2
  put x := a.put x.1 ++ b.put x.2
  get z :=
    let u := a.get z
    let v := b.get u.2
    ((u.1,v.1),v.2)
  reads := by
    rintro ⟨x,y⟩ z ⟨hx,hy⟩
    simp only [List.append_assoc,a.reads x _ hx,b.reads y _ hy]
  short := by
    intro x h
    rw [List.length_append]
    exact Nat.add_le_add (a.short _ h.1) (b.short _ h.2)
  sound := fun _ => ⟨a.sound _,b.sound _⟩

def getMany (a : Format α) : Nat → Bits → List α × Bits
  | 0, z => ([],z)
  | k+1, z =>
    let x := a.get z
    let xs := getMany a k x.2
    (x.1::xs.1,xs.2)

theorem manyReads (a : Format α) (xs : List α) (z : Bits)
    (ok : ∀ x ∈ xs, a.ok x) :
    getMany a xs.length (xs.flatMap a.put ++ z) = (xs,z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun y h => ok y (List.mem_cons_of_mem _ h))
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,getMany,
      a.reads x _ (ok x (by simp)),ih]

theorem manyShort (a : Format α) (xs : List α) (ok : ∀ x ∈ xs, a.ok x) :
    (xs.flatMap a.put).length ≤ xs.length*a.cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    specialize ih (fun y h => ok y (List.mem_cons_of_mem _ h))
    have h := a.short x (ok x (by simp))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def vec (k : Nat) (a : Format α) : Format (List α) where
  cap := k*a.cap
  ok xs := xs.length = k ∧ ∀ x ∈ xs, a.ok x
  put xs := xs.flatMap a.put
  get := getMany a k
  reads := by
    rintro xs z ⟨e,h⟩
    rw [← e]; exact manyReads a _ _ h
  short := by
    rintro xs ⟨e,h⟩
    rw [← e]; exact manyShort a _ h
  sound := by
    intro z
    induction k generalizing z with
    | zero => simp [getMany]
    | succ k ih =>
      obtain ⟨l,h⟩ := ih (a.get z).2
      exact ⟨congrArg Nat.succ l,fun x hx => by
        rcases List.mem_cons.mp hx with e|e
        · subst x; exact a.sound _
        · exact h x e⟩

def raw (k : Nat) := vec k bit
theorem rawOK (k : Nat) (x : Bits) : (raw k).ok x ↔ x.length = k := by
  simp [raw,vec,bit]

def unary (k : Nat) := List.replicate k true ++ [false]
def unUnary : Bits → Nat × Bits
  | true :: xs => let p := unUnary xs; (p.1+1,p.2)
  | false :: xs => (0,xs)
  | [] => (0,[])

theorem unaryRead (k : Nat) (z : Bits) : unUnary (unary k ++ z) = (k,z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary,List.replicate_succ],
      List.cons_append,unUnary]
    simp [ih]

def small (k : Nat) : Format Nat where
  cap := k+1
  ok i := i ≤ k
  put := unary
  get z := (min (unUnary z).1 k,(unUnary z).2)
  reads := by intro x z h; simp [unaryRead,Nat.min_eq_left h]
  short := by intro x h; simpa [unary] using h
  sound := by intro z; apply Nat.min_le_right

def encodeNat : Nat → Nat → Bits
  | 0,_ => []
  | d+1,i => decide (i%2=1) :: encodeNat d (i/2)

def decodeNat : Bits → Nat
  | [] => 0
  | b::bs => b.toNat + 2*decodeNat bs

theorem natWidth (d i : Nat) : (encodeNat d i).length = d := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [encodeNat,ih]

theorem natRound (d i : Nat) (le : i < 2^d) : decodeNat (encodeNat d i) = i := by
  induction d generalizing i with
  | zero => rw [Nat.pow_zero] at le; exact (show 0 = i by omega)
  | succ d ih =>
    rw [Nat.pow_succ] at le
    rw [encodeNat,decodeNat,ih _ (by omega)]
    by_cases h : i%2 = 1 <;> simp [h] <;> omega

theorem natBound (xs : Bits) : decodeNat xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [decodeNat,List.length_cons,Nat.pow_succ]
    cases b <;> simp <;> omega

def address (n : Nat) : Format Nat where
  cap := n
  ok i := i < 2^n
  put := encodeNat n
  get z := (decodeNat (z.take n),z.drop n)
  reads := by
    intro i z h
    have l := natWidth n i
    have left := List.take_left (l₁ := encodeNat n i) (l₂ := z)
    have right := List.drop_left (l₁ := encodeNat n i) (l₂ := z)
    rw [l] at left right
    simp [left,right,natRound n i h]
  short := fun i _ => Nat.le_of_eq (natWidth n i)
  sound := fun z => Nat.lt_of_lt_of_le (natBound (z.take n))
    (Nat.pow_le_pow_right (by decide) (by simp; apply Nat.min_le_left))

def varied (k : Nat) (a : Format α) : Format (List α) where
  cap := k+1+k*a.cap
  ok xs := xs.length ≤ k ∧ ∀ x ∈ xs, a.ok x
  put xs := unary xs.length ++ xs.flatMap a.put
  get z := getMany a ((small k).get z).1 ((small k).get z).2
  reads := by
    intro xs z h
    rw [List.append_assoc]
    have e := (small k).reads xs.length (xs.flatMap a.put ++ z) h.1
    change (small k).get (unary _ ++ _) = _ at e
    rw [e]
    exact manyReads a _ _ h.2
  short := by
    intro xs h
    rw [List.length_append]
    exact Nat.add_le_add ((small k).short _ h.1)
      (Nat.le_trans (manyShort a xs h.2) (Nat.mul_le_mul_right _ h.1))
  sound := by
    intro z
    obtain ⟨l,h⟩ := (vec ((small k).get z).1 a).sound ((small k).get z).2
    exact ⟨Nat.le_trans (Nat.le_of_eq l) ((small k).sound z),h⟩

def dep (a : Format α) (b : α → Format β) (limit : Nat)
    (bound : ∀ x, a.ok x → (b x).cap ≤ limit) : Format (α × β) where
  cap := a.cap + limit
  ok x := a.ok x.1 ∧ (b x.1).ok x.2
  put x := a.put x.1 ++ (b x.1).put x.2
  get z :=
    let u := a.get z
    let v := (b u.1).get u.2
    ((u.1,v.1),v.2)
  reads := by
    rintro ⟨x,y⟩ z ⟨hx,hy⟩
    simp only [List.append_assoc,a.reads x _ hx,(b x).reads y _ hy]
  short := by
    intro x h
    rw [List.length_append]
    exact Nat.add_le_add (a.short _ h.1)
      (Nat.le_trans ((b _).short _ h.2) (bound _ h.1))
  sound := fun _ => ⟨a.sound _,(b _).sound _⟩

theorem onto (a : Format α) (x : α) (h : a.ok x) :
    ∃ z ∈ words a.cap, (a.get z).1 = x := by
  refine ⟨a.put x ++ List.replicate (a.cap-(a.put x).length) false,?_,?_⟩
  · rw [wordMem,List.length_append,List.length_replicate]
    have := a.short x h
    omega
  · rw [a.reads _ _ h]

-- The only quantifiers in a compiled question range over bit strings.
structure Block where
  yes : Nat
  no : Nat
  test : Bits → Bits → Bool

def answerBlock (b : Block) :=
  (words b.yes).any fun y => (words b.no).all fun z => b.test y z

def compile (a : Format α) (b : Format β) (f : α → β → Bool) : Block :=
  ⟨a.cap,b.cap,fun y z => f (a.get y).1 (b.get z).1⟩

theorem compiled (a : Format α) (b : Format β) (f : α → β → Bool) :
    answerBlock (compile a b f) = true ↔ ∃ x, a.ok x ∧ ∀ y, b.ok y → f x y = true := by
  simp only [answerBlock,compile,List.any_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨u,_,hu⟩
    refine ⟨_,a.sound u,?_⟩
    intro y hy
    obtain ⟨z,hz,e⟩ := onto b y hy
    rw [← e]; exact hu z hz
  · rintro ⟨x,hx,t⟩
    obtain ⟨u,hu,e⟩ := onto a x hx
    exact ⟨u,hu,fun z _ => by rw [e]; exact t _ (b.sound z)⟩

def records (n s : Nat) := varied (3*size n s) (both (address n) bit)
def panel (n s : Nat) := raw (K n*size n s)
def pastFmt (n s : Nat) :=
  varied (3*size n s) (both (address n) (both bit (panel n s)))
def prefixFmt (n s : Nat) :=
  both (records n s) (both (small (dim n s+2)) (varied (K n*size n s) bit))
def finalFmt (n s : Nat) :=
  both (pastFmt n s) (both (panel n s) (varied (size n s) bit))
def rangeFmt (n s : Nat) := both (records n s) (small (dim n s+1))

def body (n s : Nat) : Query → Bits
  | .live es => false :: false :: (records n s).put es
  | .build es (.below j) => false :: true :: (rangeFmt n s).put (es,j)
  | .build es (.prefixQ k p) => true :: false :: (prefixFmt n s).put (es,k,p)
  | .finish h x p => true :: true :: (finalFmt n s).put (h,x,p)

def parseBody (n s : Nat) : Bits → Query
  | false::false::z => .live ((records n s).get z).1
  | false::true::z =>
    let (es,j) := ((rangeFmt n s).get z).1
    .build es (.below j)
  | true::false::z =>
    let (es,k,p) := ((prefixFmt n s).get z).1
    .build es (.prefixQ k p)
  | true::true::z =>
    let (h,x,p) := ((finalFmt n s).get z).1
    .finish h x p
  | _ => .live []

def boundQ (n s : Nat) :=
  n+1 + (s+1) + 2 + ((records n s).cap + (rangeFmt n s).cap +
    (prefixFmt n s).cap + (finalFmt n s).cap)

def encode (n s : Nat) (q : Query) := unary n ++ (unary s ++ body n s q)

def unpackQ (z : Bits) : Nat × Nat × Query :=
  let (n,u) := unUnary z
  let (s,v) := unUnary u
  (n,s,parseBody n s v)

theorem recorded (n s : Nat) (es : Errors) (h : validErrors n (3*size n s) es) :
    (records n s).ok es := ⟨h.1,fun e he => ⟨h.2 e he,trivial⟩⟩

theorem stored (n s : Nat) (h : History) (ok : validHistory n s (3*size n s) h) :
    (pastFmt n s).ok h := by
  refine ⟨by simpa [errors] using ok.1.1,?_⟩
  intro e he
  have m : (e.1,e.2.1) ∈ errors h := List.mem_map_of_mem he
  exact ⟨ok.1.2 _ m,trivial,(rawOK _ _).mpr (ok.2 _ he)⟩

theorem getPut (a : Format α) (x : α) (h : a.ok x) : a.get (a.put x) = (x,[]) := by
  simpa using a.reads x [] h

theorem bodySpec (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    parseBody n s (body n s q) = q ∧ (body n s q).length ≤
      2 + ((records n s).cap + (rangeFmt n s).cap + (prefixFmt n s).cap + (finalFmt n s).cap) := by
  cases q with
  | live es =>
    have a := recorded n s es h
    have l := (records n s).short es a
    simp only [body,parseBody,getPut _ _ a,List.length_cons]
    exact ⟨trivial,by omega⟩
  | build es q =>
    cases q with
    | below j =>
      have a : (rangeFmt n s).ok (es,j) := ⟨recorded n s es h.1,h.2⟩
      have l := (rangeFmt n s).short _ a
      simp only [body,parseBody,getPut _ _ a,List.length_cons]
      exact ⟨trivial,by omega⟩
    | prefixQ k p =>
      have a : (prefixFmt n s).ok (es,k,p) :=
        ⟨recorded n s es h.1,h.2.1,h.2.2,fun _ _ => trivial⟩
      have l := (prefixFmt n s).short _ a
      simp only [body,parseBody,getPut _ _ a,List.length_cons]
      exact ⟨trivial,by omega⟩
  | finish hs x p =>
    have a : (finalFmt n s).ok (hs,x,p) :=
      ⟨stored n s hs h.1,(rawOK _ _).mpr h.2.1,h.2.2,fun _ _ => trivial⟩
    have l := (finalFmt n s).short _ a
    simp only [body,parseBody,getPut _ _ a,List.length_cons]
    exact ⟨trivial,by omega⟩

theorem encoding (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    unpackQ (encode n s q) = (n,s,q) ∧ (encode n s q).length ≤ boundQ n s := by
  obtain ⟨e,l⟩ := bodySpec _ _ _ h
  constructor
  · simp [unpackQ,encode,unaryRead,e]
  · unfold encode boundQ
    have len (k : Nat) : (unary k).length = k+1 := by simp [unary]
    rw [List.length_append,List.length_append,len,len]
    omega

end MCSP.Binary
