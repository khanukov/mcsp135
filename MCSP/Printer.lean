import MCSP.Emitter
namespace MCSP.Logic
namespace Print
open Binary

inductive Part where
  | num (k : Nat)
  | ones (k : Nat)
  | gates (gs : Net)
  | op (o : Op)

def put (w : Bits) : Part → Bits
  | .num k => unary k ++ w
  | .ones k => List.replicate k true ++ w
  | .gates gs => sendNet gs.reverse ++ w
  | .op o => tag o ++ w

def finish (p : List Part) (w : Bits) := p.foldl put w

def fee : Part → Nat
  | .num k => k+2
  | .ones k => k+1
  | .gates gs => (sendNet gs.reverse).length + 4*gs.length + 1
  | .op _ => 1

def time (p : List Part) := total p fee

structure State where
  jobs : List Part
  data : Bits

def step : State → State
  | ⟨[],w⟩ => ⟨[],w⟩
  | ⟨.num k::p,w⟩ => ⟨.ones k::p,false::w⟩
  | ⟨.ones 0::p,w⟩ => ⟨p,w⟩
  | ⟨.ones (k+1)::p,w⟩ => ⟨.ones k::p,true::w⟩
  | ⟨.op o::p,w⟩ => ⟨p,tag o ++ w⟩
  | ⟨.gates []::p,w⟩ => ⟨p,w⟩
  | ⟨.gates (g::gs)::p,w⟩ =>
    ⟨.num g.r::.num g.l::.op g.op::.gates gs::p,w⟩

theorem cat (gs hs : Net) : sendNet (gs++hs) = sendNet gs ++ sendNet hs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [sendNet,ih]

theorem progress (x : Part) (xs : List Part) (w : Bits) :
    let s := step ⟨x::xs,w⟩
    time s.jobs < time (x::xs) ∧ finish s.jobs s.data = finish (x::xs) w := by
  cases x with
  | num k =>
    simp [step,time,fee,total_cons,finish,put,unary]
  | ones k =>
    cases k with
    | zero => simp [step,time,total_cons,fee,finish,put]
    | succ k =>
      simp [step,time,total_cons,fee,finish,put,List.replicate_succ']
  | op o => simp [step,time,total_cons,fee,finish,put]
  | gates gs =>
    cases gs with
    | nil => simp [step,time,total_cons,fee,finish,put,sendNet]
    | cons g gs =>
      have ht : (tag g.op).length = 2 := by cases g.op <;> rfl
      simp only [step,time,total_cons,fee,List.reverse_cons,cat,List.length_append,
        sendNet,List.length_cons,List.length_nil,unary,List.length_replicate,ht,
        finish,List.foldl_cons,put,List.append_assoc,List.nil_append]
      exact ⟨by omega,trivial⟩

def init (m n o k : Nat) (rev : Net) : State :=
  ⟨[.gates rev,.num k,.num o,.num n,.num m],[]⟩

def start (c : Circuit) := init c.m c.n c.out c.net.length c.net.reverse

theorem finishInit (c : Circuit) :
    finish (start c).jobs (start c).data = serialize c := by
  simp [start,init,finish,put,serialize]

theorem timeInit (c : Circuit) :
    time (start c).jobs ≤ (serialize c).length + 4*c.net.length + 5 := by
  simp only [start,init,time,total_cons,fee,List.reverse_reverse,List.length_reverse,serialize,
    List.length_append,unary,List.length_replicate,List.length_cons,List.length_nil]
  simp [total]; omega

def runFor (s : State) : Nat → State
  | 0 => s
  | t+1 => runFor (step s) t

theorem done (s : State) (t : Nat) (h : time s.jobs ≤ t) :
    runFor s t = ⟨[],finish s.jobs s.data⟩ := by
  induction t generalizing s with
  | zero =>
    rcases s with ⟨_|⟨x,xs⟩,w⟩
    · rfl
    · have u := (progress x xs w).1
      change time (x::xs) ≤ 0 at h
      omega
  | succ t ih =>
    rcases s with ⟨_|⟨x,xs⟩,w⟩
    · exact ih ⟨[],w⟩ (Nat.zero_le _)
    · obtain ⟨u,p⟩ := progress x xs w
      change time (x::xs) ≤ t+1 at h
      rw [runFor,ih _ (by omega),p]
end Print
end MCSP.Logic
