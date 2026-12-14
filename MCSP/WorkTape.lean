import MCSP.CircuitMachine
namespace MCSP.Logic.Tape
open Binary

-- Finite control with a one-way program stream and a two-way Boolean work tape.
-- The two lists on the work tape form a zipper, with the left part reversed.
inductive Target where
  | first (op : Op)
  | second (op : Op) (x : Bool)
  | result

inductive Return where
  | next
  | operand (op : Op) (x : Bool)
  | append (x : Bool)

inductive Mode where
  | start | tag1 | tag2 (x : Bool)
  | seek (p : Target)
  | home (k : Return)
  | sweep (x : Bool)
  | halt (x : Bool)

structure State where
  mode : Mode
  prog : Bits
  left : Bits
  right : Bits

def readBit (p : Target) (x : Bool) : Mode :=
  match p with
  | .first o => .home (.operand o x)
  | .second o b => .home (.append (o.run b x))
  | .result => .halt x

def resume : Return → Mode
  | .next => .start
  | .operand o x => .seek (.second o x)
  | .append b => .sweep b

def step : State → State
  | ⟨.start,true::z,l,r⟩ => ⟨.tag1,z,l,r⟩
  | ⟨.start,false::z,l,r⟩ => ⟨.seek .result,z,l,r⟩
  | ⟨.tag1,b::z,l,r⟩ => ⟨.tag2 b,z,l,r⟩
  | ⟨.tag2 b,c::z,l,r⟩ => ⟨.seek (.first (parseOp [b,c])),z,l,r⟩
  | ⟨.seek p,true::z,l,b::r⟩ => ⟨.seek p,z,b::l,r⟩
  | ⟨.seek p,false::z,l,b::r⟩ => ⟨readBit p b,z,l,b::r⟩
  | ⟨.home k,z,b::l,r⟩ => ⟨.home k,z,l,b::r⟩
  | ⟨.home k,z,[],r⟩ => ⟨resume k,z,[],r⟩
  | ⟨.sweep x,z,l,b::r⟩ => ⟨.sweep x,z,b::l,r⟩
  | ⟨.sweep x,z,l,[]⟩ => ⟨.home .next,z,l,[x]⟩
  | v => v

def cells (s : State) := s.left.length + s.right.length

inductive Trace (d : Nat) : State → Nat → State → Prop where
  | idle {x} : cells x ≤ d → Trace d x 0 x
  | tick {x y t} : cells x ≤ d → Trace d (step x) t y → Trace d x (t+1) y

variable {d i j : Nat} {x y z : State}
theorem join (h : Trace d x i y) (g : Trace d y j z) : Trace d x (i+j) z := by
  induction h with
  | idle => simpa
  | tick l _ ih => rw [Nat.succ_add]; exact .tick l (ih g)
theorem move (x : State) (l : cells x ≤ d) (u : cells (step x) ≤ d) :
    Trace d x 1 (step x) := .tick l (.idle u)

theorem rewind (k : Return) (z l r : Bits) (h : l.length+r.length ≤ d) :
    Trace d ⟨.home k,z,l,r⟩ (l.length+1) ⟨resume k,z,[],l.reverse++r⟩ := by
  induction l generalizing r with
  | nil => exact .tick (x := ⟨.home k,z,[],r⟩) h (.idle h)
  | cons b l ih =>
    rw [List.length_cons] at h
    have t := ih (b::r) (by simp; omega)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .tick (x := ⟨.home k,z,b::l,r⟩) h t

theorem seek (p : Target) (z l r : Bits) (i : Nat) (h : l.length+r.length ≤ d)
    (u : i < r.length) :
    ∃ a b, a.reverse++b = l.reverse++r ∧ a.length = l.length+i ∧
      Trace d ⟨.seek p,unary i ++ z,l,r⟩ (i+1) ⟨readBit p (get r i),z,a,b⟩ := by
  induction i generalizing l r with
  | zero =>
    cases r with
    | nil => contradiction
    | cons b r =>
      exact ⟨_,_,rfl,rfl,.tick (x:=⟨.seek p,unary 0++z,l,b::r⟩) h (.idle h)⟩
  | succ i ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      simp only [List.length_cons] at h u
      obtain ⟨a,t,e,j,g⟩ := ih (b::l) r (by simp; omega) (by omega)
      refine ⟨a,t,by simpa using e,by simp at j; omega,?_⟩
      rw [show unary (i+1) = true::unary i by simp [unary,List.replicate_succ]]
      exact .tick (x:=⟨.seek p,(true::unary i)++z,l,b::r⟩) h g

theorem fetch (p : Target) (k : Return) (z w : Bits) (i : Nat) (h : w.length ≤ d)
    (u : i < w.length) (eq : readBit p (get w i) = .home k) :
    Trace d ⟨.seek p,unary i ++ z,[],w⟩ (i+1+(i+1)) ⟨resume k,z,[],w⟩ := by
  obtain ⟨a,b,e,j,g⟩ := seek p z [] w i (by simpa) u
  simp only [List.reverse_nil,List.nil_append,List.length_nil,Nat.zero_add] at e j
  have l := congrArg List.length e
  simp only [List.length_append,List.length_reverse] at l
  rw [eq] at g
  have t := rewind k z a b (d:=d) (by omega)
  rw [e,j] at t
  exact join g t

theorem sweep (x : Bool) (z l r : Bits) (h : l.length+r.length+1 ≤ d) :
    Trace d ⟨.sweep x,z,l,r⟩ (r.length+1) ⟨.home .next,z,r.reverse++l,[x]⟩ := by
  induction r generalizing l with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at h
    exact .tick (x:=⟨.sweep x,z,l,[]⟩) (by simp [cells]; omega) (.idle h)
  | cons b r ih =>
    rw [List.length_cons] at h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .tick (x:=⟨.sweep x,z,l,b::r⟩) (by simp [cells]; omega) (ih (b::l) (by simp; omega))

theorem append (x : Bool) (z w : Bits) (h : w.length+1 ≤ d) :
    Trace d ⟨.sweep x,z,[],w⟩ (w.length+1+(w.length+1)) ⟨.start,z,[],w++[x]⟩ := by
  have t := sweep x z [] w (d:=d) (by simpa)
  have u := rewind .next z w.reverse [x] (d:=d) (by simpa)
  simp only [List.append_nil,List.length_reverse,List.reverse_reverse] at t u
  exact join t u

def listing : Net → Nat → Bits
  | [],o => false::unary o
  | g::gs,o => true :: (tag g.op ++ (unary g.l ++ (unary g.r ++ listing gs o)))

theorem instruction (w : Bits) (g : Gate) (gs : Net) (o : Nat)
    (h : w.length+1 ≤ d) (l : g.l < w.length) (r : g.r < w.length) :
    ∃ t ≤ 6*d+3, Trace d ⟨.start,listing (g::gs) o,[],w⟩ t
      ⟨.start,listing gs o,[],w++[g.op.run (get w g.l) (get w g.r)]⟩ := by
  have a := fetch (.first g.op) (.operand g.op (get w g.l)) (unary g.r ++ listing gs o)
    w g.l (d:=d) (by omega) l rfl
  have b := fetch (.second g.op (get w g.l)) (.append (g.op.run (get w g.l) (get w g.r)))
    (listing gs o) w g.r (d:=d) (by omega) r rfl
  have c := append (g.op.run (get w g.l) (get w g.r)) (listing gs o) w h
  have p := join (join a b) c
  have head : Trace d ⟨.start,listing (g::gs) o,[],w⟩ 3
      ⟨.seek (.first g.op),unary g.l ++ (unary g.r ++ listing gs o),[],w⟩ := by
    rcases g with ⟨op,i,j⟩
    cases op <;> apply Trace.tick <;> try simp [cells]; omega
    all_goals apply Trace.tick <;> try simp [cells,step,listing,tag]; omega
    all_goals apply Trace.tick <;> try simp [cells,step,listing,tag]; omega
    all_goals exact .idle (by simp [cells,step,listing,tag]; omega)
  exact ⟨_,by omega,join head p⟩
end MCSP.Logic.Tape

namespace MCSP.Logic.Tape

def bound (d : Nat) := d*(6*d+3)+d+2

theorem computes (w : Bits) (gs : Net) (o d : Nat) (h : w.length+gs.length ≤ d)
    (l : legal w.length gs) (out : o < w.length+gs.length) :
    ∃ t ≤ gs.length*(6*d+3)+d+2, ∃ a b, Trace d ⟨.start,listing gs o,[],w⟩ t
      ⟨.halt (get (evalNet w gs) o),[],a,b⟩ := by
  induction gs generalizing w with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at out h
    obtain ⟨a,b,_,_,p⟩ := seek .result [] [] w o (d:=d) (by simpa) out
    rw [List.append_nil] at p
    refine ⟨o+1+1,by simp; omega,a,b,?_⟩
    exact .tick (x:=⟨.start,listing [] o,[],w⟩) (by simpa [cells]) p
  | cons g gs ih =>
    rw [List.length_cons] at h out ⊢
    obtain ⟨v,u,p⟩ := instruction w g gs o (d:=d) (by omega) l.1 l.2.1
    let t := w ++ [g.op.run (get w g.l) (get w g.r)]
    have eq : t.length = w.length+1 := by simp [t]
    obtain ⟨q,k,a,b,r⟩ := ih t (by omega) (by rw [eq]; exact l.2.2) (by omega)
    exact ⟨v+q,by rw [Nat.succ_mul gs.length]; omega,a,b,join p r⟩

def exec (x : State) : Nat → State
  | 0 => x
  | t+1 => exec (step x) t

theorem execution {x y : State} {d t : Nat} (p : Trace d x t y) (k : Nat)
    (b : t ≤ k) (stop : step y = y) : exec x k = y := by
  induction p generalizing k with
  | idle =>
    induction k with
    | zero => rfl
    | succ k ih => rw [exec,stop]; exact ih (Nat.zero_le _)
  | tick _ _ ih =>
    cases k with
    | zero => omega
    | succ k => exact ih k (by omega) stop

def input (c : Circuit) (y u : Bits) : State :=
  ⟨.start,listing c.net c.out,[],inputs ⟨y,u⟩⟩

def evaluate (c : Circuit) (y u : Bits) (d : Nat) :=
  match (exec (input c y u) (bound d)).mode with
  | .halt v => v
  | _ => false

theorem circuitRun (c : Circuit) (y u : Bits) (d : Nat) (l : c.valid)
    (cy : y.length = c.m) (cu : u.length = c.n) (h : 2+c.m+c.n+c.net.length ≤ d) :
    evaluate c y u d = c.eval y u ∧
      ∃ t ≤ bound d, ∃ a b, Trace d (input c y u) t ⟨.halt (c.eval y u),[],a,b⟩ := by
  let w := inputs ⟨y,u⟩
  have len : w.length = 2+c.m+c.n := by simp [w,inputs,cy,cu]; omega
  obtain ⟨t,k,a,b,p⟩ := computes w c.net c.out d (by omega)
    (by rw [len]; exact l.1) (by rw [len]; exact l.2)
  have le : t ≤ bound d := by
    have := Nat.mul_le_mul_right (6*d+3) (show c.net.length ≤ d by omega)
    unfold bound; omega
  change Trace d (input c y u) t ⟨.halt (c.eval y u),[],a,b⟩ at p
  exact ⟨by unfold evaluate; rw [execution p _ le rfl],t,le,a,b,p⟩

theorem listingSize (gs : Net) (o d a : Nat) (l : legal a gs) (h : a+gs.length ≤ d)
    (u : o < d) : (listing gs o).length ≤ gs.length*(2*d+5)+d+1 := by
  induction gs generalizing a with
  | nil => simp [listing,Binary.unary]; omega
  | cons g gs ih =>
    rw [List.length_cons] at h
    have ht : (tag g.op).length = 2 := by cases g.op <;> rfl
    obtain ⟨x,y,z⟩ := l
    specialize ih (a+1) z (by omega)
    simp only [listing,List.length_cons,List.length_append,Binary.unary,List.length_replicate,
      List.length_nil,ht,Nat.succ_mul gs.length]; omega
end MCSP.Logic.Tape
