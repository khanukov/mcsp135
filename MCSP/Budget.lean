import MCSP.Prices
namespace MCSP.Logic
open Streaming Binary
variable {n s b : Nat}

theorem piecesBound (l k : Nat) (z : Bus) :
    (pieces l z k).length = k ∧ ∀ x ∈ pieces l z k, x.length ≤ l := by
  induction k generalizing z with
  | zero => simp [pieces]
  | succ k ih =>
    obtain ⟨a,t⟩ := ih (z.drop l)
    rw [pieces]
    refine ⟨by simp [a],?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · simp; omega
    exact t x h

theorem accCost (k j : Nat) (ps : List F) (l : k+1 ≤ b) (t : Nat)
    (h : ∀ p ∈ ps, mass p ≤ t) :
    mass (accumulate k j ps) ≤ ps.length*(b*(t+4)+1)+1 := by
  induction ps with
  | nil => simp [accumulate,mass]
  | cons p ps ih =>
    have le := h p (by simp)
    specialize ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have up : volume (update k p) ≤ b*(t+4) := by
      apply mapCost _ _ _ _ (by simpa)
      intro i _
      cases i <;> simp only [increase,O,A,mass,C] <;> omega
    rw [accumulate,bankMass,List.length_cons,Nat.succ_mul ps.length]
    omega

theorem panelCost (v : Room n s b) (z a : Bus) (la : a.length ≤ b) :
    mass (panelF n s z a) ≤ panelP b := by
  have b0 := v.panel
  have c := v.code
  have init : volume ((testRow (K n) 0).map C) ≤ b*1 :=
    mapCost _ _ _ _ (by simpa [testRow]) (by intro i _; simp [C,mass])
  obtain ⟨l,h⟩ := piecesBound (size n s) (K n) z
  unfold panelF
  dsimp only
  rw [bankMass]
  have p := accCost (K n) ((K n+1)/2)
    ((pieces (size n s) z (K n)).map (fun x => parseF n s x a true)) b0 (parseP b)
    (by
      intro x hx
      obtain ⟨u,g,rfl⟩ := List.mem_map.mp hx
      exact parseCost v u _ _ (Nat.le_trans (h u g) (by omega)) la)
  rw [List.length_map,l] at p
  have := Nat.mul_le_mul_right (b*(parseP b+4)+1) (show K n ≤ b by omega)
  unfold panelP
  omega

theorem prefixCost (p : Bits) (x : Bus) : mass (prefixF p x) ≤ 4*p.length+1 := by
  induction p generalizing x with
  | nil => simp [prefixF,C,mass]
  | cons b bs ih =>
    cases x with
    | nil => simp [prefixF,C,mass]
    | cons x xs => specialize ih xs; simp only [prefixF,A,E,C,mass,List.length_cons]; omega

theorem dotCost (x y : Bus) : mass (dotF x y) ≤ 4*x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [dotF,C,mass]
  | cons x xs ih =>
    cases y with
    | nil => simp [dotF,C,mass]
    | cons y ys => specialize ih ys; simp only [dotF,A,X,mass,List.length_cons]; omega

theorem sameCost (x y : Bus) : mass (same x y) ≤ 4*x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [same,C,mass]
  | cons x xs ih =>
    cases y with
    | nil => simp [same,C,mass]
    | cons y ys => specialize ih ys; simp only [same,A,E,mass,List.length_cons]; omega

theorem lessCost (x : Bus) (i : Nat) (l : x.length ≤ b) :
    mass (lessF x i) ≤ x.length*(4*b+9)+1 := by
  induction x generalizing i with
  | nil => simp [lessF,C,mass]
  | cons a x ih =>
    rw [List.length_cons] at l
    specialize ih (i/2) (by omega)
    simp only [lessF,O,A,N,C,X,mass,digits,List.length_cons,Nat.succ_mul x.length]
    omega

def readP (b : Nat) := b*(2*(b*(4*b+9)+1)+8*b+panelP b+20)+panelP b
theorem readCost (v : Room n s b) (a : Bus) (h : History) (z : Bits) (la : a.length ≤ b)
    (lh : h.length ≤ b) : mass (readF n s a h z) ≤ readP b := by
  unfold readP
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ lh) _)
  clear lh
  induction h generalizing z with
  | nil => simpa [readF] using panelCost v (lit z) a la
  | cons t h ih =>
    rcases t with ⟨i,x,y⟩
    specialize ih y
    have p := panelCost v (lit z) a la
    have q := lessCost a i la
    have := Nat.mul_le_mul_right (4*b+9) la
    simp only [readF,mux,A,O,N,X,C,mass,digits,List.length_cons,Nat.succ_mul h.length]
    omega

def badP (b : Nat) := b*(consistentP b + parseP b + panelP b + 3)+1
def collideP (b : Nat) := b*(8*b+3+1)+1
def rivalsP (b : Nat) := b*(badP b+4*b+collideP b+7)+1

theorem powerCost (l k : Nat) (good : Bus → F) (x : Bus) (t : Nat)
    (ok : ∀ c : Bus, c.length ≤ l → mass (good c) ≤ t) :
    mass (powerF l good x k) ≤ k*(t+1)+1 := by
  induction k generalizing x with
  | zero => simp [powerF,C,mass]
  | succ k ih =>
    specialize ih (x.drop l)
    have := ok (x.take l) (by simp; omega)
    simp only [powerF,A,mass,Nat.succ_mul k]; omega

theorem badCost (v : Room n s b) (es : Errors) (z a x : Bus)
    (la : a.length ≤ b) (le : es.length ≤ b) :
    mass (badF n s es z a x) ≤ badP b := by
  unfold badP badF
  refine Nat.le_trans (powerCost _ _ _ _ (consistentP b+parseP b+panelP b+2) ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ v.copies) 1)
  intro c h
  have lc : c.length ≤ b := by have := v.code; omega
  have p := panelCost v z a la
  have f := parseCost v c a true lc la
  have d := consistentCost v es c lc le
  simp only [A,X,mass]; omega

def rect (b : Nat) (m : List Bus) := m.length ≤ b ∧ ∀ r ∈ m, r.length ≤ b

theorem collideCost (m : List Bus) (x y : Bus) (h : rect b m) :
    mass (collide m x y) ≤ collideP b := by
  apply allCost _ _ _ (8*b+3) h.1
  intro r hr
  have := h.2 r hr
  have a := dotCost r x
  have t := dotCost r y
  simp only [E,mass]; omega

theorem rivalCost (p : Bus → F) (ms : List (List Bus)) (ys : List Bus) (x : Bus)
    (hp : ∀ y, mass (p y) ≤ badP b) (lm : ms.length ≤ b) (r : ∀ m ∈ ms, rect b m)
    (t : rect b ys) : mass (rivalsF p ms ys x) ≤ rivalsP b := by
  unfold rivalsP
  refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.mul_le_mul_right _ lm) 1)
  clear lm
  induction ms generalizing ys with
  | nil => cases ys <;> simp [rivalsF,C,mass]
  | cons m ms ih =>
    cases ys with
    | nil => simp [rivalsF,C,mass]
    | cons y ys =>
      have ta := t.1
      rw [List.length_cons] at ta
      have l := t.2 y (by simp)
      specialize ih ys (fun a h => r a (List.mem_cons_of_mem _ h))
        ⟨by omega,fun a h => t.2 a (List.mem_cons_of_mem _ h)⟩
      have z := collideCost m x y (r m (by simp))
      have f := hp y
      have u := sameCost y x
      simp only [rivalsF,A,N,X,C,mass,List.length_cons,Nat.succ_mul ms.length]
      omega
end MCSP.Logic
