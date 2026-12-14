import MCSP.Interpreter
namespace MCSP.Logic
open Binary Streaming

def known (n i : Nat) := lit ((List.range n).map i.testBit)
theorem knownOK (e : Env) (n i : Nat) : represents e n (known n i) i := mapLit _ _
theorem reprDecode (e : Env) (x : Bus) :
    represents e x.length x (decodeNat (bits e x)) := by
  unfold represents
  induction x with
  | nil => rfl
  | cons p xs ih =>
    change val e p :: bits e xs = (List.range (xs.length+1)).map (decodeNat (val e p::bits e xs)).testBit
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,decodeNat,Nat.testBit_zero]
    have a : (val e p).toNat < 2 := by cases val e p <;> decide
    have t : ((val e p).toNat + 2*decodeNat (bits e xs)) / 2 = decodeNat (bits e xs) := by omega
    simp only [Function.comp_def,Nat.testBit_succ,t]
    congr 1
    · cases val e p <;> simp <;> omega

def validF (n s : Nat) (c : Bus) :=
  O (parseF n s c (known n 0) false) (parseF n s c (known n 0) true)
theorem validSpec (e : Env) (r : Bits) (n s : Nat) (c : Bus) :
    run e r (validF n s c) = valid n s (bits e c) := by
  apply Bool.eq_iff_iff.mpr
  rw [validF,rO,Bool.or_eq_true,parseSpec _ _ _ _ _ _ 0 _ (knownOK _ _ _),
    parseSpec _ _ _ _ _ _ 0 _ (knownOK _ _ _),valid]
  cases parse n s (bits e c) 0 with
  | none => simp
  | some b => cases b <;> simp

theorem outputSpec (e : Env) (r : Bits) (n s : Nat) (c addr : Bus) (i : Nat)
    (h : represents e n addr i) :
    run e r (parseF n s c addr true) = circuit n s (bits e c) i := by
  apply Bool.eq_iff_iff.mpr
  rw [parseSpec _ _ _ _ _ _ i _ h,circuit]
  cases parse n s (bits e c) i <;> simp

def consistentF (n s : Nat) (es : Errors) (c : Bus) :=
  A (validF n s c) (allF es (fun p => E (parseF n s c (known n p.1) true) (C p.2)))
theorem consistentSpec (e : Env) (r : Bits) (n s : Nat) (es : Errors) (c : Bus) :
    run e r (consistentF n s es c) = consistentCode n s es (bits e c) := by
  simp only [consistentF,consistentCode,rA,validSpec,runAll,rE,rC,
    outputSpec _ _ _ _ _ _ _ (knownOK _ _ _)]

def pieces (l : Nat) (z : Bus) : Nat → List Bus
  | 0 => []
  | k+1 => z.take l :: pieces l (z.drop l) k
theorem piecesSpec (e : Env) (l : Nat) (z : Bus) (k : Nat) :
    (pieces l z k).map (bits e) = chunks l (bits e z) k := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => simp [pieces,chunks,ih]

-- The bank stores the threshold bits of the running Hamming weight.
def testRow (k a : Nat) := (List.range (k+1)).map fun j => decide (j ≤ a)
def increase (p : F) : Nat → F
  | 0 => C true
  | j+1 => O (.reg (j+1)) (A p (.reg j))
def update (k : Nat) (p : F) := (List.range (k+1)).map (increase p)
theorem thresholdBit (e : Env) (k a j : Nat) (le : j ≤ k) :
    run e (testRow k a) (.reg j) = decide (j ≤ a) := by
  rw [run,testRow,List.getElem?_map,List.getElem?_range (by omega)]; rfl

theorem updateSpec (e : Env) (k a : Nat) (p : F) :
    row e (testRow k a) (update k p) = testRow k (a + (run e (testRow k a) p).toNat) := by
  unfold row update
  rw [List.map_map]
  apply List.map_congr_left
  intro j h
  rw [List.mem_range] at h
  cases j with
  | zero => simp [increase]
  | succ j =>
    simp only [Function.comp_apply,increase,rO,rA,thresholdBit e k a (j+1) (by omega),
      thresholdBit e k a j (by omega)]
    cases run e (testRow k a) p <;> simp <;> omega

def accumulate (k j : Nat) : List F → F
  | [] => .reg j
  | p::ps => .bank (update k p) (accumulate k j ps)

theorem accSpec (e : Env) (k j n s : Nat) (addr : Bus) (i a : Nat) (xs : List Bus)
    (h : represents e n addr i) (le : j ≤ k) :
    run e (testRow k a) (accumulate k j (xs.map (fun c => parseF n s c addr true))) =
    decide (j ≤ a + (keep ((xs.map (bits e)).map (circuit n s)) i true).length) := by
  induction xs generalizing a with
  | nil => simp [accumulate,thresholdBit _ _ _ _ le,keep]
  | cons c cs ih =>
    rw [List.map_cons,accumulate,bankEq,updateSpec,outputSpec _ _ _ _ _ _ i h,ih,
      List.map_cons,List.map_cons]
    simp only [keep,List.filter_cons]
    cases circuit n s (bits e c) i <;> simp <;> omega

def panelF (n s : Nat) (z addr : Bus) : F :=
  let k := K n
  .bank ((testRow k 0).map C) (accumulate k ((k+1)/2)
    ((pieces (size n s) z k).map (fun c => parseF n s c addr true)))

theorem panelSpec (e : Env) (r : Bits) (n s : Nat) (z addr : Bus) (i : Nat)
    (h : represents e n addr i) :
    run e r (panelF n s z addr) = predAt n s (bits e z) i := by
  have row0 : row e r ((testRow (K n) 0).map C) = testRow (K n) 0 := by
    simp [row,Function.comp_def]
  unfold panelF
  dsimp only
  rw [bankEq,row0,accSpec _ _ _ _ _ _ i _ _ h (by omega),piecesSpec,Nat.zero_add,predAt,vote]
  have t := splitCount ((chunks (size n s) (bits e z) (K n)).map (circuit n s)) i
  rw [List.length_map,chunkCount] at t
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]; omega
end MCSP.Logic
