import MCSP.Controller
namespace MCSP.Driver
open Streaming Binary Program

def base (n s : Nat) := both (address (n+1)) (pastFmt n s)
def rangeData (n s : Nat) := both (base n s)
  (both (small (dim n s+2)) (both (small (dim n s+1)) (small (rounds n s))))
def fillData (n s : Nat) := both (base n s)
  (both (small (dim n s+2)) (both (varied (K n * size n s) bit) (small (K n * size n s))))
def emitData (n s : Nat) := both (finalFmt n s) (small (size n s))

def pack (n s : Nat) : Mode → Bits
  | .wait st => unary 0 ++ save n s st
  | .check i h => unary 1 ++ (base n s).put (i,h)
  | .range i h l u r => unary 2 ++ (rangeData n s).put ((i,h),l,u,r)
  | .panel i h k p r => unary 3 ++ (fillData n s).put ((i,h),k,p,r)
  | .test h x => unary 4 ++ (both (pastFmt n s) (Binary.panel n s)).put (h,x)
  | .output h x p r => unary 5 ++ (emitData n s).put ((h,x,p),r)
  | .halt none => unary 6
  | .halt (some c) => unary 7 ++ c

def unpack (n s : Nat) (z : Bits) : Mode :=
  let (tag,b) := unUnary z
  match tag with
  | 0 => .wait (restore n s b)
  | 1 => let (i,h) := ((base n s).get b).1; .check i h
  | 2 => let ((i,h),l,u,r) := ((rangeData n s).get b).1; .range i h l u r
  | 3 => let ((i,h),k,p,r) := ((fillData n s).get b).1; .panel i h k p r
  | 4 => let (h,x) := ((both (pastFmt n s) (Binary.panel n s)).get b).1; .test h x
  | 5 => let ((h,x,p),r) := ((emitData n s).get b).1; .output h x p r
  | 7 => .halt (some b)
  | _ => .halt none

def capacity (n s : Nat) := 8 + storage n s + (base n s).cap +
  (rangeData n s).cap + (fillData n s).cap + (both (pastFmt n s) (Binary.panel n s)).cap +
  (emitData n s).cap + size n s

theorem addrBound (n i : Nat) (bs : Bits) (e : i + bs.length = 2^n) :
    (address (n+1)).ok i := by
  change i < 2^(n+1)
  have p : 0 < 2^n := Nat.pow_pos (by decide)
  rw [Nat.pow_succ]; omega

theorem memory (n s : Nat) (bs : Bits) (m : Mode) (ok : config n s bs m) :
    unpack n s (pack n s m) = m ∧ (pack n s m).length ≤ capacity n s := by
  have len (k : Nat) : (unary k).length = k+1 := by simp [unary]
  unfold capacity
  cases m with
  | wait st =>
    have v : healthy n s st := by
      cases st with
      | dead => trivial
      | live i h x =>
        obtain ⟨e,t⟩ := ok
        exact ⟨by omega,t⟩
    obtain ⟨r,l⟩ := regSpec _ _ _ v
    simp only [pack,unpack,unaryRead,r,List.length_append,len]
    exact ⟨trivial,by omega⟩
  | check i h =>
    have v : (base n s).ok (i,h) := ⟨addrBound _ _ _ ok.1,stored _ _ _ ok.2⟩
    have l := (base n s).short _ v
    simp only [pack,unpack,unaryRead,getPut _ _ v,List.length_append,len]
    exact ⟨trivial,by omega⟩
  | range i h a u r =>
    obtain ⟨e,t,l,b,c⟩ := ok
    have v : (rangeData n s).ok ((i,h),a,u,r) :=
      ⟨⟨addrBound _ _ _ e,stored _ _ _ t⟩,show a ≤ dim n s + 2 by omega,b,c⟩
    have z := (rangeData n s).short _ v
    simp only [pack,unpack,unaryRead,getPut _ _ v,List.length_append,len]
    exact ⟨trivial,by omega⟩
  | panel i h k p r =>
    obtain ⟨e,t,l,b⟩ := ok
    have v : (fillData n s).ok ((i,h),k,p,r) :=
      ⟨⟨addrBound _ _ _ e,stored _ _ _ t⟩,l,⟨show p.length ≤ K n * size n s by omega,
        fun _ _ => trivial⟩,show r ≤ K n * size n s by omega⟩
    have z := (fillData n s).short _ v
    simp only [pack,unpack,unaryRead,getPut _ _ v,List.length_append,len]
    exact ⟨trivial,by omega⟩
  | test h x =>
    have v : (both (pastFmt n s) (Binary.panel n s)).ok (h,x) :=
      ⟨stored _ _ _ ok.2.1,(rawOK _ _).mpr ok.2.2⟩
    have z := (both (pastFmt n s) (Binary.panel n s)).short _ v
    simp only [pack,unpack,unaryRead,getPut _ _ v,List.length_append,len]
    exact ⟨trivial,by omega⟩
  | output h x p r =>
    obtain ⟨_,t,l,b⟩ := ok
    have v : (emitData n s).ok ((h,x,p),r) :=
      ⟨⟨stored _ _ _ t,(rawOK _ _).mpr l,show p.length ≤ size n s by omega,
      fun _ _ => trivial⟩,show r ≤ size n s by omega⟩
    have z := (emitData n s).short _ v
    simp only [pack,unpack,unaryRead,getPut _ _ v,List.length_append,len]
    exact ⟨trivial,by omega⟩
  | halt c =>
    cases c with
    | none => exact ⟨rfl,by rw [pack,len]; omega⟩
    | some c =>
      have e := ok.2 c rfl
      simp only [pack,unpack,unaryRead,List.length_append,len,e]
      exact ⟨trivial,by omega⟩

def charged : Action → Nat
  | .query .. => 1
  | _ => 0

def stepBits (o : Bits → Bool) (n s : Nat) (z bs : Bits) : Bits × Bits × Nat :=
  let a := instr n s (unpack n s z)
  let (m,xs) := next o n s bs a
  (pack n s m,xs,charged a)

def loop (o : Bits → Bool) (n s : Nat) (z bs : Bits) (used : Nat) : Nat → Bits × Bits × Nat
  | 0 => (z,bs,used)
  | t+1 =>
    let v := stepBits o n s z bs
    loop o n s v.1 v.2.1 (used + v.2.2) t

theorem accounting (n s : Nat) (bs : Bits) (m : Mode)
    (ok : approved n s (sem n s bs m)) :
    charged (instr n s m) + calls (finiteTruth n s)
      (sem n s (rest n s bs m).2 (rest n s bs m).1) =
    calls (finiteTruth n s) (sem n s bs m) := by
  rw [unfoldSem n s bs m] at ok ⊢
  unfold rest
  cases e : instr n s m with
  | jump => simp [charged,next,view]
  | stop => simp [charged,next,view,sem,calls]
  | input => cases bs <;> simp [charged,next,view]
  | query q f =>
    rw [e,view] at ok
    simp only [charged,next,(interface _ _ _ ok.1).1,view,calls]
    omega

def timeLeft (n s : Nat) (m : Mode) (bs : Bits) :=
  calls (finiteTruth n s) (sem n s bs m)

theorem loopEq (n s : Nat) (bs : Bits) (m : Mode) (used t : Nat)
    (ok : approved n s (sem n s bs m)) (v : config n s bs m) :
    let z := loop Binary.accepts n s (pack n s m) bs used t
    let a := execute Binary.accepts n s bs m t
    z.1 = pack n s a.1 ∧ z.2.1 = a.2 ∧
      z.2.2 + timeLeft n s a.1 a.2 = used + timeLeft n s m bs := by
  induction t generalizing bs m used with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨eq,_⟩ := memory n s bs m v
    obtain ⟨l,r,c⟩ := ih _ _ (used+charged (instr n s m))
      (follows _ _ _ _ ok).1 (preserve _ _ _ _ ok v)
    simp only [loop,stepBits,eq,execute]
    refine ⟨l,r,?_⟩
    exact c.trans (by rw [Nat.add_assoc]; exact congrArg (used+·) (accounting n s bs m ok))

def startBits (n s : Nat) := pack n s start
def trace (n s : Nat) (bs : Bits) := loop Binary.accepts n s (startBits n s) bs 0

theorem machineSpec (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits) (len : bs.length = 2^n) :
    (∀ t, (trace n s bs t).1.length ≤ capacity n s ∧
      sane n s (trace n s bs t).2.1 (unpack n s (trace n s bs t).1)) ∧
    (trace n s bs (limit n s)).2.2 ≤ limitCalls n s ∧
    (trace n s bs (limit n s)).2.1 = [] ∧
    ∃ c, unpack n s (trace n s bs (limit n s)).1 = .halt c ∧ result (solves n s bs) c := by
  obtain ⟨u,c,eq,res⟩ := direct n s hn hs bs len
  have e : online n s bs = sem n s bs start := startEq _ _ _ _ _
  obtain ⟨ok,k,_⟩ := Streaming.main n s hn hs bs len
  rw [e] at ok k
  have v : config n s bs start := ⟨by simpa,by simp [validHistory,validErrors,errors]⟩
  have sim (t : Nat) :
      (trace n s bs t).1 = pack n s (run n s bs t).1 ∧
      (trace n s bs t).2.1 = (run n s bs t).2 ∧
      (trace n s bs t).2.2 + timeLeft n s (run n s bs t).1 (run n s bs t).2 =
        0 + timeLeft n s start bs := loopEq _ _ _ _ 0 t ok v
  constructor
  · intro t
    obtain ⟨x,y,_⟩ := sim t
    obtain ⟨a,l⟩ := memory _ _ _ _ (u t).1
    rw [x,y,a]
    exact ⟨l,u t⟩
  · obtain ⟨x,y,b⟩ := sim (limit n s)
    have r := (memory _ _ _ _ (u (limit n s)).1).1
    rw [x,y,r,eq]
    refine ⟨?_,rfl,c,rfl,res⟩
    rw [Nat.zero_add] at b
    exact Nat.le_trans (Nat.le.intro b) k

#print axioms machineSpec
end MCSP.Driver
