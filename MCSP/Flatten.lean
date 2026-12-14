import MCSP.Layout
namespace MCSP.Logic
structure Gate where
  op : Op
  l : Nat
  r : Nat

abbrev Net := List Gate
def get (w : Bits) (i : Nat) := w[i]?.getD false

def evalNet (w : Bits) : Net → Bits
  | [] => w
  | g::gs => evalNet (w ++ [g.op.run (get w g.l) (get w g.r)]) gs

def legal (base : Nat) : Net → Prop
  | [] => True
  | g::gs => g.l < base ∧ g.r < base ∧ legal (base+1) gs

def inputs (e : Env) := [false,true] ++ (e.y ++ e.u)
def pinId (m n : Nat) : Pin → Nat
  | .c b => b.toNat
  | .y i => if i < m then 2+i else 0
  | .u i => if i < n then 2+(m+i) else 0

def idx (ctx : List Nat) (i : Nat) := ctx[i]?.getD 0

mutual
def emit (m n : Nat) (ctx : List Nat) (b : Nat) : F → Net × Nat
  | .pin p => ([],pinId m n p)
  | .reg i => ([],idx ctx i)
  | .gate op x y =>
    let (u,i) := emit m n ctx b x
    let (v,j) := emit m n ctx (b+u.length) y
    (u ++ v ++ [⟨op,i,j⟩],b+u.length+v.length)
  | .bank xs y =>
    let (u,js) := emitRow m n ctx b xs
    let (v,j) := emit m n js (b+u.length) y
    (u++v,j)
def emitRow (m n : Nat) (ctx : List Nat) (b : Nat) : List F → Net × List Nat
  | [] => ([],[])
  | x::xs =>
    let (u,i) := emit m n ctx b x
    let (v,js) := emitRow m n ctx (b+u.length) xs
    (u++v,i::js)
end

theorem evalAppend (w : Bits) (u v : Net) :
    evalNet w (u++v) = evalNet (evalNet w u) v := by
  induction u generalizing w with
  | nil => rfl
  | cons g u ih => simp [evalNet,ih]

theorem evalLen (w : Bits) (u : Net) : (evalNet w u).length = w.length + u.length := by
  induction u generalizing w with
  | nil => rfl
  | cons g u ih => simp [evalNet,ih]; omega

theorem legalAppend (b : Nat) (u v : Net) (l : legal b u) (r : legal (b+u.length) v) :
    legal b (u++v) := by
  induction u generalizing b with
  | nil => exact r
  | cons g u ih =>
    exact ⟨l.1,l.2.1,ih _ l.2.2 (by rw [show b+1+u.length = b+(g::u).length by simp; omega]; exact r)⟩

def At (w : Bits) (i : Nat) (v : Bool) := i < w.length ∧ get w i = v
def Represents (w : Bits) (ctx : List Nat) (r : Bits) :=
  ∀ i, At w (idx ctx i) (get r i)
def Initial (e : Env) (w : Bits) :=
  ∀ p, At w (pinId e.y.length e.u.length p) (val e p)

theorem initOK (e : Env) : Initial e (inputs e) := by
  intro p
  cases p with
  | c b => cases b <;> simp [At,inputs,get,pinId,val]
  | y i =>
    by_cases h : i < e.y.length
    · simp [At,inputs,get,pinId,h,val,Nat.add_comm 2 i,List.getElem?_append_left h]; omega
    · simp [At,inputs,get,pinId,h,val,List.getElem?_eq_none (Nat.le_of_not_lt h)]
  | u i =>
    by_cases h : i < e.u.length
    · simp [At,inputs,get,pinId,h,val,Nat.add_comm 2 (e.y.length+i),
        List.getElem?_append_right (Nat.le_add_right e.y.length i),Nat.add_sub_cancel_left]
    · simp [At,inputs,get,pinId,h,val,List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem stable {w : Bits} {i : Nat} {x : Bool} (h : At w i x) (u : Net) :
    At (evalNet w u) i x := by
  induction u generalizing w with
  | nil => exact h
  | cons g u ih =>
    apply ih
    exact ⟨by simp; have := h.1; omega,by simp only [get,List.getElem?_append_left h.1]; exact h.2⟩

theorem getLast (w : Bits) (x : Bool) : get (w++[x]) w.length = x := by
  simp [get]

def Correct (e : Env) (f : F) :=
  ∀ (w : Bits) (ctx : List Nat) (r : Bits), Initial e w → Represents w ctx r →
    let (u,i) := emit e.y.length e.u.length ctx w.length f
    legal w.length u ∧ u.length ≤ mass f ∧ At (evalNet w u) i (run e r f)

def RowCorrect (e : Env) (fs : List F) :=
  ∀ (w : Bits) (ctx : List Nat) (r : Bits), Initial e w → Represents w ctx r →
    let (u,js) := emitRow e.y.length e.u.length ctx w.length fs
    legal w.length u ∧ u.length ≤ (fs.map mass).sum ∧ Represents (evalNet w u) js (row e r fs)

theorem emitSpec (e : Env) (f : F) : Correct e f := by
  induction f using F.rec (motive_2 := RowCorrect e) with
  | pin p =>
    intro w ctx r a _
    simp only [emit,run,evalNet]
    exact ⟨trivial,Nat.zero_le _,a p⟩
  | reg i =>
    intro w ctx r _ b
    simp only [emit,run,evalNet]
    exact ⟨trivial,Nat.zero_le _,b i⟩
  | gate op x y hx hy =>
    intro w ctx r a b
    simp only [emit,run,mass]
    specialize hx w ctx r a b
    generalize emit e.y.length e.u.length ctx w.length x = p at hx ⊢
    rcases p with ⟨u,i⟩
    obtain ⟨l,k,t⟩ := hx
    specialize hy (evalNet w u) ctx r (fun p => stable (a p) u) (fun j => stable (b j) u)
    rw [evalLen] at hy
    generalize emit e.y.length e.u.length ctx (w.length+u.length) y = p at hy ⊢
    rcases p with ⟨v,j⟩
    obtain ⟨l',k',t'⟩ := hy
    have q := stable t v
    have ih := q.1
    have jh := t'.1
    rw [evalLen,evalLen] at ih jh
    refine ⟨legalAppend _ _ _ (legalAppend _ _ _ l l') ?_,?_,?_⟩
    · simp only [List.length_append,legal]; exact ⟨by omega,by omega,trivial⟩
    · simp only [List.length_append,List.length_cons,List.length_nil]; omega
    · simp only [evalAppend,evalNet,q.2,t'.2]
      have eq := evalLen (evalNet w u) v
      rw [evalLen w u] at eq
      rw [← eq]
      exact ⟨by simp,getLast _ _⟩
  | bank xs y hx hy =>
    intro w ctx r a b
    simp only [emit,run,mass]
    specialize hx w ctx r a b
    generalize emitRow e.y.length e.u.length ctx w.length xs = p at hx ⊢
    rcases p with ⟨u,js⟩
    obtain ⟨l,k,t⟩ := hx
    specialize hy (evalNet w u) js (row e r xs) (fun p => stable (a p) u) t
    rw [evalLen] at hy
    generalize emit e.y.length e.u.length js (w.length+u.length) y = p at hy ⊢
    rcases p with ⟨v,j⟩
    obtain ⟨l',k',t'⟩ := hy
    refine ⟨legalAppend _ _ _ l l',?_,?_⟩
    · simp only [List.length_append]; exact Nat.le.step (Nat.add_le_add k k')
    · rw [evalAppend]; exact t'
  | nil =>
    intro w ctx r a _
    simp only [emitRow,evalNet]
    refine ⟨trivial,Nat.zero_le _,?_⟩
    intro j
    have q := a (.c false)
    simpa [idx,row,get,pinId,val] using q
  | cons x xs hx hy =>
    intro w ctx r a b
    simp only [emitRow,List.map_cons,List.sum_cons]
    specialize hx w ctx r a b
    generalize emit e.y.length e.u.length ctx w.length x = p at hx ⊢
    rcases p with ⟨u,i⟩
    obtain ⟨l,k,t⟩ := hx
    specialize hy (evalNet w u) ctx r (fun p => stable (a p) u) (fun j => stable (b j) u)
    rw [evalLen] at hy
    generalize emitRow e.y.length e.u.length ctx (w.length+u.length) xs = p at hy ⊢
    rcases p with ⟨v,js⟩
    obtain ⟨l',k',t'⟩ := hy
    refine ⟨legalAppend _ _ _ l l',?_,?_⟩
    · simp only [List.length_append]; exact Nat.add_le_add k k'
    · rw [evalAppend]
      intro j
      cases j with
      | zero => exact stable t v
      | succ j => exact t' j
end MCSP.Logic
