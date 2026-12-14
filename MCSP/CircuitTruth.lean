import MCSP.PriceBound
namespace MCSP.Logic
open Binary Streaming Growth

structure Circuit where
  m : Nat
  n : Nat
  net : Net
  out : Nat

def Circuit.valid (c : Circuit) :=
  legal (2+c.m+c.n) c.net ∧ c.out < 2+c.m+c.n+c.net.length

def Circuit.eval (c : Circuit) (y u : Bits) :=
  get (evalNet (inputs ⟨y,u⟩) c.net) c.out

def Circuit.block (c : Circuit) : Block := ⟨c.m,c.n,c.eval⟩
def build (m n : Nat) (f : F) : Circuit :=
  let (g,i) := emit m n [] (2+m+n) f
  ⟨m,n,g,i⟩

theorem flatCorrect (y u : Bits) (f : F) :
    let c := build y.length u.length f
    c.valid ∧ c.net.length ≤ mass f ∧ c.eval y u = run ⟨y,u⟩ [] f := by
  let e : Env := ⟨y,u⟩
  have start : Represents (inputs e) [] [] := by
    intro i
    simpa [idx,get,pinId,val] using initOK e (.c false)
  have h := emitSpec e f (inputs e) [] [] (initOK e) start
  have l : (inputs e).length = 2+y.length+u.length := by simp [inputs,e]; omega
  rw [l] at h
  obtain ⟨v,b,q,r⟩ := h
  rw [evalLen,l] at q
  exact ⟨⟨v,q⟩,b,r⟩

theorem buildCost (m n : Nat) (f : F) :
    (build m n f).valid ∧ (build m n f).net.length ≤ mass f := by
  obtain ⟨v,k,_⟩ := flatCorrect (List.replicate m false) (List.replicate n false) f
  simp only [List.length_replicate] at v k
  exact ⟨v,k⟩

def compiler (n s : Nat) (q : Query) :=
  let t := question n s (normal q)
  build t.yes t.no (matrix n s q)

theorem pointwise (n s : Nat) (q : Query) (y u : Bits)
    (l : y.length = (question n s (normal q)).yes)
    (t : u.length = (question n s (normal q)).no) :
    (compiler n s q).eval y u = (question n s (normal q)).test y u := by
  have h := (flatCorrect y u (matrix n s q)).2.2
  rw [l,t] at h
  exact h.trans (matrixSpec _ _ _ ⟨y,u⟩ [] t)

theorem truthSpec (n s : Nat) (q : Query) :
    answerBlock (compiler n s q).block = finiteTruth n s q := by
  rw [← normalSpec n s q,← blocksCorrect]
  apply Bool.eq_iff_iff.mpr
  simp only [answerBlock,List.any_eq_true,List.all_eq_true,wordMem]
  constructor
  · rintro ⟨y,l,u⟩
    exact ⟨y,l,fun z h => (pointwise _ _ _ y z l h).symm.trans (u z h)⟩
  · rintro ⟨y,l,u⟩
    exact ⟨y,l,fun z h => (pointwise _ _ _ y z l h).trans (u z h)⟩

def tag : Op → Bits
  | .meet => [false,false]
  | .join => [false,true]
  | .eq => [true,false]
  | .xor => [true,true]
def parseOp : Bits → Op
  | false::false::_ => .meet
  | false::true::_ => .join
  | true::false::_ => .eq
  | _ => .xor

def sendNet : Net → Bits
  | [] => []
  | g::gs => tag g.op ++ (unary g.l ++ (unary g.r ++ sendNet gs))

def readNet : Nat → Bits → Net
  | 0, _ => []
  | k+1, z =>
    let (i,t) := unUnary (z.drop 2)
    let (j,u) := unUnary t
    ⟨parseOp z,i,j⟩ :: readNet k u

theorem netRound (gs : Net) : readNet gs.length (sendNet gs) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rcases g with ⟨o,i,j⟩
    cases o <;> simp [readNet,sendNet,tag,parseOp,unaryRead,ih]

def serialize (c : Circuit) :=
  unary c.m ++ (unary c.n ++ (unary c.out ++ (unary c.net.length ++ sendNet c.net)))

def parseNet (z : Bits) : Circuit :=
  let (m,t) := unUnary z
  let (n,t) := unUnary t
  let (o,t) := unUnary t
  let (k,t) := unUnary t
  ⟨m,n,readNet k t,o⟩

theorem roundTrip (c : Circuit) : parseNet (serialize c) = c := by
  simp [serialize,parseNet,unaryRead,netRound]

-- Every accepted word must be the canonical serialization of a legal circuit.
def checkNet (b : Nat) : Net → Bool
  | [] => true
  | g::gs => decide (g.l < b) && decide (g.r < b) && checkNet (b+1) gs

theorem checkSpec (b : Nat) (gs : Net) : checkNet b gs = true ↔ legal b gs := by
  induction gs generalizing b with
  | nil => simp [checkNet,legal]
  | cons g gs ih => simp [checkNet,legal,ih,and_assoc]

def circuitTruth (z : Bits) : Bool :=
  let c := parseNet z
  (serialize c == z) && checkNet (2+c.m+c.n) c.net &&
    decide (c.out < 2+c.m+c.n+c.net.length) && answerBlock c.block

theorem circuitSpec (z : Bits) :
    circuitTruth z = true ↔ ∃ c : Circuit, z = serialize c ∧ c.valid ∧
      ∃ y : Bits, y.length = c.m ∧ ∀ u : Bits, u.length = c.n → c.eval y u = true := by
  have ans (c : Circuit) : answerBlock c.block = true ↔
      ∃ y : Bits, y.length = c.m ∧ ∀ u : Bits, u.length = c.n → c.eval y u = true := by
    simp [answerBlock,Circuit.block,List.any_eq_true,List.all_eq_true,wordMem]
  simp only [circuitTruth,Bool.and_eq_true,beq_iff_eq,checkSpec,decide_eq_true_eq,ans]
  constructor
  · rintro ⟨⟨⟨eq,l⟩,o⟩,a⟩
    exact ⟨_,eq.symm,⟨l,o⟩,a⟩
  · rintro ⟨c,rfl,⟨l,o⟩,a⟩
    rw [roundTrip]
    exact ⟨⟨⟨rfl,l⟩,o⟩,a⟩

theorem compilerCorrect (n s : Nat) (q : Query) :
    circuitTruth (serialize (compiler n s q)) = finiteTruth n s q := by
  have v : (compiler n s q).valid := (buildCost _ _ _).1
  apply Bool.eq_iff_iff.mpr
  simp only [circuitTruth,roundTrip,Bool.and_eq_true,checkSpec,decide_eq_true_eq,truthSpec]
  simp [v.1,v.2]

theorem sendBound (gs : Net) (a b : Nat) (l : legal a gs) (h : a+gs.length ≤ b) :
    (sendNet gs).length ≤ gs.length*(2*b+4) := by
  induction gs generalizing a with
  | nil => simp [sendNet]
  | cons g gs ih =>
    obtain ⟨u,v,l⟩ := l
    rw [List.length_cons] at h
    specialize ih (a+1) l (by omega)
    have len : (tag g.op).length = 2 := by cases g.op <;> rfl
    simp only [sendNet,List.length_append,len,unary,List.length_replicate,List.length_cons,
      List.length_nil,Nat.succ_mul gs.length]
    omega

def printP (b : Nat) := b*(2*b+4)+4*b+4
theorem printBound (c : Circuit) (v : c.valid) (b : Nat) (h : 2+c.m+c.n+c.net.length ≤ b) :
    (serialize c).length ≤ printP b := by
  have t := sendBound c.net _ _ v.1 h
  have := Nat.mul_le_mul_right (2*b+4) (show c.net.length ≤ b by omega)
  have := v.2
  simp only [serialize,unary,List.length_replicate,List.length_append,List.length_cons,
    List.length_nil,printP]
  omega

def netCap (n s : Nat) := 2+envelope n s+priceF (roof n s)
def queryCap (n s : Nat) := printP (netCap n s)

theorem normalCompact (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    compact n s (3*size n s) (normal q) := by
  cases q with
  | build es t => cases t with
    | below j =>
      have u : j ≤ dim n s+1 := h.2
      exact ⟨h.1,by omega,Nat.zero_le _⟩
    | prefixQ => exact h
  | _ => exact h

theorem compilerSize (n s : Nat) (q : Query) (h : compact n s (3*size n s) q) :
    let c := compiler n s q
    c.valid ∧ 2+c.m+c.n+c.net.length ≤ netCap n s ∧ (serialize c).length ≤ queryCap n s := by
  obtain ⟨l,r⟩ := Binary.shape _ _ _ (normalCompact _ _ _ h)
  let f := matrix n s q
  let t := question n s (normal q)
  obtain ⟨v,k⟩ := buildCost t.yes t.no f
  have a := Nat.le_trans k (matrixCost n s q h)
  have p : 2+t.yes+t.no+(build t.yes t.no f).net.length ≤ netCap n s := by
    change t.yes ≤ yMax n s at l
    change t.no ≤ uMax n s at r
    unfold netCap envelope; omega
  exact ⟨v,p,printBound _ v _ p⟩

theorem netPoly : Poly netCap := add (add (const 2) polyEnvelope) pricePoly
theorem queryPoly : Poly queryCap :=
  add (add (mul netPoly (add (mul (const 2) netPoly) (const 4))) (mul (const 4) netPoly)) (const 4)
end MCSP.Logic
