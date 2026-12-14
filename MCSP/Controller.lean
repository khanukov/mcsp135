import MCSP.Gates
namespace MCSP.Driver
open Streaming Program Binary

inductive Mode where
  | wait (st : State)
  | check (i : Nat) (h : History)
  | range (i : Nat) (h : History) (lo hi r : Nat)
  | panel (i : Nat) (h : History) (k : Nat) (p : Bits) (left : Nat)
  | test (h : History) (x : Bits)
  | output (h : History) (x p : Bits) (left : Nat)
  | halt (c : Option Bits)

inductive Action where
  | stop (c : Option Bits)
  | jump (m : Mode)
  | input (eof : Mode) (next : Bool → Mode)
  | query (q : Query) (next : Bool → Mode)

-- No representation of the version space occurs on the execution path.
def instr (n s : Nat) : Mode → Action
  | .wait .dead => .input (.halt none) (fun _ => .wait .dead)
  | .wait (.live i h x) => .input (.test h x) (fun b =>
      if predAt n s x i = b then .wait (.live (i+1) h x)
      else .check (i+1) ((i,b,x)::h))
  | .check i h => .query (.live (errors h)) (fun b =>
      if b then .range i h 0 (dim n s+1) (rounds n s) else .wait .dead)
  | .range i h l _ 0 => .jump (.panel i h l [] (K n*size n s))
  | .range i h l u (r+1) =>
    let mid := (l+u)/2
    .query (.build (errors h) (.below mid)) (fun b =>
      if b then .range i h l mid r else .range i h (mid+1) u r)
  | .panel i h _ p 0 => .jump (.wait (.live i h p))
  | .panel i h k p (r+1) => .query (.build (errors h) (.prefixQ k (p++[false])))
      (fun b => .panel i h k (p++[!b]) r)
  | .test h x => .query (.finish h x []) (fun b =>
      if b then .output h x [] (size n s) else .halt none)
  | .output _ _ p 0 => .jump (.halt (some p))
  | .output h x p (r+1) => .query (.finish h x (p++[false]))
      (fun b => .output h x (p++[!b]) r)
  | .halt c => .stop c

def next (o : Bits → Bool) (n s : Nat) (bs : Bits) : Action → Mode × Bits
  | .stop c => (.halt c,bs)
  | .jump m => (m,bs)
  | .input eof f => match bs with
    | [] => (eof,[])
    | b::xs => (f b,xs)
  | .query q f => (f (o (encode n s q)),bs)

abbrev P := Program Query (Option Bits)
def sem (n s : Nat) (bs : Bits) : Mode → P
  | .wait st => drive n s st bs
  | .check i h => restart n s h (fun x => drive n s (.live i h x) bs)
  | .range i h lo hi r =>
    chain (liftQ (errors h) (chain (bisect Instance.Query.below lo hi r)
      (fun k => recover (Instance.Query.prefixQ k) [] (K n*size n s))))
      (fun x => drive n s (.live i h x) bs)
  | .panel i h k p r => chain (liftQ (errors h)
      (recover (Instance.Query.prefixQ k) p r)) (fun x => drive n s (.live i h x) bs)
  | .test h x => finish n s h x
  | .output h x p r => chain (recover (Query.finish h x) p r) (fun c => .done (some c))
  | .halt c => .done c

def view (n s : Nat) (bs : Bits) : Action → P
  | .stop c => .done c
  | .jump m => sem n s bs m
  | .input eof f => match bs with
    | [] => sem n s [] eof
    | b::xs => sem n s xs (f b)
  | .query q f => .ask q (fun b => sem n s bs (f b))

theorem unfoldSem (n s : Nat) (bs : Bits) (m : Mode) :
    sem n s bs m = view n s bs (instr n s m) := by
  cases m with
  | wait st =>
    cases st with
    | dead => cases bs <;> rfl
    | live i h x =>
      cases bs with
      | nil => rfl
      | cons b bs =>
        simp only [sem,drive,step,instr,view]
        split
        · rfl
        · exact startEq _ _ _ _ _
  | check i h =>
    rw [sem,restart,instr,view]
    congr 1
    funext b
    cases b
    · exact (deadDrive _ _ _).symm
    · rfl
  | range i h l u r =>
    cases r with
    | zero => rfl
    | succ r =>
      simp only [sem,bisect,chain,liftQ,instr,view]
      congr 1
      funext b; cases b <;> rfl
  | panel i h k p r => cases r <;> rfl
  | test h x => rw [sem,finish,instr,view]; congr 1; funext b; cases b <;> rfl
  | output h x p r => cases r <;> rfl
  | halt => rfl

def slack : Mode → Nat
  | .wait _ => 2
  | .check _ _ => 0
  | .range .. => 4
  | .panel .. => 3
  | .test .. => 1
  | .output .. => 1
  | .halt _ => 0

def IsStop : Mode → Prop
  | .halt _ => True
  | _ => False

def rankKey (n s : Nat) (bs : Bits) (m : Mode) :=
  5*(bs.length+calls (finiteTruth n s) (sem n s bs m))+slack m

def rest (n s : Nat) (bs : Bits) (m : Mode) :=
  next Binary.accepts n s bs (instr n s m)

theorem follows (n s : Nat) (bs : Bits) (m : Mode)
    (ok : approved n s (sem n s bs m)) :
    let (a,xs) := rest n s bs m
    approved n s (sem n s xs a) ∧
    runQ (finiteTruth n s) (sem n s xs a) = runQ (finiteTruth n s) (sem n s bs m) ∧
    xs.length + calls (finiteTruth n s) (sem n s xs a) +
      (match instr n s m with
       | .query .. => 1
       | .input .. => if bs.isEmpty then 0 else 1
       | _ => 0) =
      bs.length + calls (finiteTruth n s) (sem n s bs m) := by
  simp only [rest,unfoldSem n s bs m] at ok ⊢
  cases e : instr n s m with
  | stop c =>
    rw [e] at ok
    exact ⟨ok,rfl,by simp [next,view,sem,calls]⟩
  | jump a =>
    rw [e] at ok
    exact ⟨ok,rfl,by simp [next,view]⟩
  | input eof f =>
    rw [e] at ok
    cases bs <;> exact ⟨ok,rfl,by simp [next,view]; try omega⟩
  | query q f =>
    rw [e,view] at ok
    have eq := (interface _ _ _ ok.1).1
    simp only [next,eq,view,runQ,calls]
    exact ⟨ok.2,trivial,by omega⟩

theorem decrease (n s : Nat) (bs : Bits) (m : Mode)
    (ok : approved n s (sem n s bs m)) (go : ¬ IsStop m) :
    rankKey n s (rest n s bs m).2 (rest n s bs m).1 < rankKey n s bs m := by
  have fact := (follows n s bs m ok).2.2
  have low : slack (rest n s bs m).1 < 5 := by cases (rest n s bs m).1 <;> simp [slack]
  unfold rankKey
  unfold rest next at low ⊢
  suffices e : (match instr n s m with
       | .query .. => 1
       | .input .. => if bs.isEmpty then 0 else 1
       | _ => 0) = 0 → slack (rest n s bs m).1 < slack m by unfold rest next at e; omega
  cases m with
  | halt => exact False.elim (go trivial)
  | wait st => cases st <;> cases bs <;> simp [instr,rest,next,slack]
  | range i h l u r => cases r <;> simp [instr,rest,next,slack]
  | panel i h k p r => cases r <;> simp [instr,rest,next,slack]
  | output h x p r => cases r <;> simp [instr,rest,next,slack]
  | _ => simp [instr]

def config (n s : Nat) (bs : Bits) : Mode → Prop
  | .wait .dead => True
  | .wait (.live i h x) => i+bs.length = 2^n ∧ validHistory n s (3*size n s) h ∧
      x.length = K n*size n s
  | .check i h => i+bs.length = 2^n ∧ validHistory n s (3*size n s) h
  | .range i h l u r => i+bs.length = 2^n ∧ validHistory n s (3*size n s) h ∧
      l ≤ u+1 ∧ u ≤ dim n s + 1 ∧ r ≤ rounds n s
  | .panel i h k p r => i+bs.length = 2^n ∧ validHistory n s (3*size n s) h ∧
      k ≤ dim n s + 2 ∧ p.length+r = K n*size n s
  | .test h x => bs = [] ∧ validHistory n s (3*size n s) h ∧ x.length = K n*size n s
  | .output h x p r => bs = [] ∧ validHistory n s (3*size n s) h ∧
      x.length = K n*size n s ∧ p.length+r = size n s
  | .halt c => bs = [] ∧ ∀ z, c = some z → z.length = size n s

theorem preserve (n s : Nat) (bs : Bits) (m : Mode)
    (ok : approved n s (sem n s bs m)) (v : config n s bs m) :
    config n s (rest n s bs m).2 (rest n s bs m).1 := by
  have post := (follows n s bs m ok).1
  cases m with
  | wait st =>
    cases st with
    | dead => cases bs <;> simp [rest,instr,next,config]
    | live i h x =>
      obtain ⟨len,hv,xv⟩ := v
      cases bs with
      | nil => exact ⟨rfl,hv,xv⟩
      | cons b bs =>
        rw [List.length_cons] at len
        simp only [rest,instr,next] at post ⊢
        split at post <;> rename_i e
        · rw [if_pos e]; exact ⟨by omega,hv,xv⟩
        · rw [if_neg e]
          refine ⟨by omega,post.1,?_⟩
          intro t ht
          rcases List.mem_cons.mp ht with eq|mem
          · subst t; exact xv
          · exact hv.2 _ mem
  | check i h =>
    obtain ⟨l,hv⟩ := v
    simp only [rest,instr,next]
    split
    · exact ⟨l,hv,Nat.zero_le _,Nat.le_refl _,Nat.le_refl _⟩
    · trivial
  | range i h l u r =>
    obtain ⟨len,hv,a,b,c⟩ := v
    cases r with
    | zero => exact ⟨len,hv,by omega,Nat.zero_add _⟩
    | succ r =>
      simp only [rest,instr,next]
      split <;> exact ⟨len,hv,by omega,by omega,by omega⟩
  | panel i h k p r =>
    obtain ⟨len,hv,b,c⟩ := v
    cases r with
    | zero => exact ⟨len,hv,c⟩
    | succ r => exact ⟨len,hv,b,by simp; omega⟩
  | test h x =>
    obtain ⟨len,hv,xv⟩ := v
    simp only [rest,instr,next]
    split
    · exact ⟨len,hv,xv,Nat.zero_add _⟩
    · exact ⟨len,by simp⟩
  | output h x p r =>
    obtain ⟨len,hv,xv,l⟩ := v
    cases r with
    | zero => exact ⟨len,by intro z e; cases e; exact l⟩
    | succ r => exact ⟨len,hv,xv,by simp; omega⟩
  | halt c => exact v

def limit (n s : Nat) := 5*(2^n+limitCalls n s)

-- Direct recursion uses one controller step per unit of fuel.
def execute (o : Bits → Bool) (n s : Nat) (bs : Bits) (m : Mode) : Nat → Mode × Bits
  | 0 => (m,bs)
  | t+1 =>
    let v := next o n s bs (instr n s m)
    execute o n s v.2 v.1 t

def sane (n s : Nat) (bs : Bits) (m : Mode) :=
  config n s bs m ∧ match instr n s m with
    | .query q _ => fits n s (encode n s q)
    | _ => True

theorem consistentStep (n s : Nat) (bs : Bits) (m : Mode)
    (ok : approved n s (sem n s bs m)) (v : config n s bs m) : sane n s bs m := by
  refine ⟨v,?_⟩
  rw [unfoldSem] at ok
  cases e : instr n s m <;> try trivial
  rw [e,view] at ok
  exact (interface _ _ _ ok.1).2

theorem controller (n s : Nat) (bs : Bits) (m : Mode)
    (ok : approved n s (sem n s bs m)) (v : config n s bs m) (t : Nat) :
    let p := execute Binary.accepts n s bs m t
    sane n s p.2 p.1 ∧
    (rankKey n s bs m ≤ t → p = (.halt (runQ (finiteTruth n s) (sem n s bs m)),[])) := by
  induction t generalizing bs m with
  | zero =>
    refine ⟨consistentStep _ _ _ _ ok v,?_⟩
    intro small
    by_cases stop : IsStop m
    · cases m <;> try contradiction
      exact Prod.ext rfl v.1
    · have h := decrease n s bs m ok stop
      omega
  | succ t ih =>
    have p := preserve _ _ _ _ ok v
    obtain ⟨a,e,_⟩ := follows _ _ _ _ ok
    obtain ⟨x,y⟩ := ih _ _ a p
    refine ⟨x,fun small => ?_⟩
    rw [← e]
    apply y
    by_cases stop : IsStop m
    · cases m <;> try contradiction
      rename_i c
      have empty : bs = [] := v.1
      subst bs
      exact Nat.zero_le _
    · have h := decrease n s bs m ok stop
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h small)

def start := Mode.check 0 []
def run (n s : Nat) (bs : Bits) (t : Nat) := execute Binary.accepts n s bs start t

theorem direct (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits) (len : bs.length = 2^n) :
    (∀ t, sane n s (run n s bs t).2 (run n s bs t).1) ∧
    ∃ c, run n s bs (limit n s) = (.halt c,[]) ∧ result (solves n s bs) c := by
  have e : online n s bs = sem n s bs start := startEq _ _ _ _ _
  obtain ⟨ok,k,_⟩ := Streaming.main n s hn hs bs len
  have r := (verifiedQueries n s bs len).2
  rw [← onlineEq,e] at r
  rw [e] at ok k
  have v : config n s bs start := ⟨by simpa,by simp [validHistory,validErrors,errors]⟩
  have b : rankKey n s bs start ≤ limit n s := by
    unfold rankKey start limit limitCalls
    rw [len,slack,Nat.add_zero]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left k _)
  exact ⟨fun t => (controller _ _ _ _ ok v t).1,_,(controller _ _ _ _ ok v _).2 b,r⟩
#print axioms direct
end MCSP.Driver
