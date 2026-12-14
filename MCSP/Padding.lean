import MCSP.Matrix
namespace MCSP.Logic
open Binary Streaming

-- Pad on the left. The new rows cannot destroy an existing isolation.
def pad (d a : Nat) (m : Matrix) : Matrix := List.replicate a (List.replicate d false) ++ m

theorem padHit (d a : Nat) (m : Matrix) (x y : Bits) :
    hits (pad d a m) (x,y) = hits m (x,y) := by
  have sameZero (p : Bits) : dot (List.replicate d false) p = false := by
    induction d generalizing p with
    | zero => cases p <;> rfl
    | succ d ih => cases p <;> simp [List.replicate_succ,dot,ih]
  apply Bool.eq_iff_iff.mpr
  simp [hits,image,pad,sameZero]

theorem padChallenge (d a : Nat) (p : Bits → Bool) (ms : List Matrix) (ys : List Bits) (x : Bits) :
    challenge p (ms.map (pad d a)) ys x = challenge p ms ys x := by
  induction ms generalizing ys with
  | nil => rfl
  | cons m ms ih => cases ys <;> simp [challenge,padHit,ih]

theorem boundedMono (n s : Nat) (es : Errors) (z : Bits) (k j : Nat) (l : k ≤ j)
    (h : bounded n s es k z) : bounded n s es j z := by
  obtain ⟨t,ms,hm,f⟩ := h
  let d := dim n s
  refine ⟨t,ms.map (pad d (j-k)),?_,?_⟩
  · obtain ⟨a,b⟩ := (memTuples _ _ _).mp hm
    refine (memTuples _ _ _).mpr ⟨by simpa,?_⟩
    intro y hy
    obtain ⟨m,u,rfl⟩ := List.mem_map.mp hy
    obtain ⟨e,r⟩ := (memTuples _ _ _).mp (b m u)
    refine (memTuples _ _ _).mpr ⟨by simp [pad,e]; omega,?_⟩
    intro row hr
    rcases List.mem_append.mp hr with a|a
    · rw [(List.mem_replicate.mp a).2]; exact (wordMem _ _).mpr (by simp [d])
    exact r _ a
  · intro i hi x hx ys hy
    simpa only [matrixTest,padChallenge] using f i hi x hx ys hy

theorem rangeSpec (n s : Nat) (es : Errors) (j : Nat) :
    finiteTruth n s (.build es (.below j)) = finiteTruth n s (.build es (.prefixQ j [])) := by
  apply Bool.eq_iff_iff.mpr
  simp only [finiteTruth,List.any_eq_true,List.mem_range,checkSpec,extSpec,List.nil_append,wordMem]
  constructor
  · rintro ⟨k,l,z,b,c⟩
    exact ⟨z,b,boundedMono _ _ _ _ k j (by omega) c⟩
  · rintro ⟨z,b,c⟩
    exact ⟨j,by omega,z,b,c⟩

def lessF : Bus → Nat → F
  | [],v => C (decide (0<v))
  | x::xs,v => O (lessF xs (v/2)) (A (digit xs (v/2))
      (A (N (.pin x)) (C (decide (v%2=1)))))

theorem lessSpec (e : Env) (r : Bits) (x : Bus) (v : Nat) :
    run e r (lessF x v) = decide (decodeNat (bits e x) < v) := by
  induction x generalizing v with
  | nil => simp [lessF,bits,decodeNat]
  | cons x xs ih =>
    rw [lessF,rO,ih,rA,digitSpec,rA,rN,run,rC]
    change _ = decide (decodeNat (val e x :: bits e xs) < v)
    rw [decodeNat]
    apply Bool.eq_iff_iff.mpr
    cases val e x <;> simp <;> omega

def readF (n s : Nat) (addr : Bus) : History → Bits → F
  | [],z => panelF n s (lit z) addr
  | (i,b,y)::h,z => mux (lessF addr i) (readF n s addr h y)
      (mux (digit addr i) (C b) (panelF n s (lit z) addr))

theorem readSpec (e : Env) (r : Bits) (n s : Nat) (addr : Bus) (h : History) (z : Bits)
    (a : addr.length = n) :
    run e r (readF n s addr h z) = Streaming.read n s h z (decodeNat (bits e addr)) := by
  subst n
  induction h generalizing z with
  | nil => rw [readF,Streaming.read,panelSpec _ _ _ _ _ _ _ (reprDecode e addr),mapLit]
  | cons t h ih =>
    rcases t with ⟨i,b,y⟩
    simp only [readF,rMux,rC,lessSpec,digitSpec,ih,panelSpec _ _ _ _ _ _ _ (reprDecode e addr),
      mapLit,decide_eq_true_eq,Streaming.read]
end MCSP.Logic
