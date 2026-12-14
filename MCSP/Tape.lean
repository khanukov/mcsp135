import MCSP.Registers
namespace MCSP.Binary
open Streaming Program
variable {A B : Type}

-- The query track grows right. During erasure, remove the most recent cell.
-- The controller supplies the next request and a continuation; no charge for
-- generating that request is inferred from the communication clock.
inductive Port (A : Type) where
  | ready (p : Program Bits A)
  | send (stack pending : Bits) (f : Bool → Program Bits A)
  | reset (stack : Bits) (answer : Bool) (f : Bool → Program Bits A)

def cells : Port A → Nat
  | .ready _ => 0
  | .send w _ _ => w.length
  | .reset w _ _ => w.length

def tick : Port A → Port A
  | .ready (.done a) => .ready (.done a)
  | .ready (.ask z f) => .send [] z f
  | .send w (b::bs) f => .send (b::w) bs f
  | .send w [] f => .reset w (accepts w.reverse) f
  | .reset (_::w) b f => .reset w b f
  | .reset [] b f => .ready (f b)

inductive Path (cap : Nat) : Port A → Nat → Port A → Prop where
  | zero {x} : cells x ≤ cap → Path cap x 0 x
  | next {x t y} : cells x ≤ cap → Path cap (tick x) t y → Path cap x (t+1) y

theorem join {cap j k : Nat} {x y z : Port A} (h : Path cap x j y) (g : Path cap y k z) :
    Path cap x (j+k) z := by
  induction h with
  | zero => rw [Nat.zero_add]; exact g
  | next h _ ih => rw [Nat.succ_add]; exact .next h (ih g)

theorem clearTrack (cap : Nat) (w : Bits) (b : Bool) (f : Bool → Program Bits A)
    (h : w.length ≤ cap) :
    Path cap (.reset w b f) (w.length+1) (.ready (f b)) := by
  induction w with
  | nil => exact .next (Nat.zero_le _) (.zero (Nat.zero_le _))
  | cons a w ih =>
    rw [List.length_cons] at h
    exact .next h (ih (by omega))

theorem sendTrack (cap : Nat) (w z : Bits) (f : Bool → Program Bits A)
    (h : w.length + z.length ≤ cap) :
    Path cap (.send w z f) (w.length+2*z.length+2) (.ready (f (accepts (w.reverse++z)))) := by
  induction z generalizing w with
  | nil =>
    simp only [List.length_nil,List.append_nil,Nat.mul_zero,Nat.add_zero] at h ⊢
    exact .next h (clearTrack cap w _ f h)
  | cons b z ih =>
    rw [List.length_cons] at h ⊢
    have v := ih (b::w) (by simp only [List.length_cons]; omega)
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] at v
    rw [show w.length+2*(z.length+1)+2 = (w.length+1+2*z.length+2)+1 by omega]
    exact .next (show w.length ≤ cap by omega) v

theorem track (n s : Nat) (p : Program Bits A) (h : safe accepts (fits n s) p) :
    Path (boundQ n s) (.ready p) (2*written p + 3*calls accepts p)
      (.ready (.done (runQ accepts p))) ∧
    written p ≤ calls accepts p * boundQ n s := by
  induction p with
  | done a => exact ⟨.zero (Nat.zero_le _),by simp [written,calls]⟩
  | ask z f ih =>
    have le := h.1.1
    obtain ⟨a,b⟩ := ih _ h.2
    have send := sendTrack (boundQ n s) [] z f (by simpa)
    simp only [List.length_nil,List.reverse_nil,List.nil_append,Nat.zero_add] at send
    have first : Path (boundQ n s) (.ready (.ask z f)) (2*z.length+2+1)
        (.ready (f (accepts z))) := .next (Nat.zero_le _) send
    have t := join first a
    rw [written,calls,runQ]
    constructor
    · rw [show 2*(z.length + written (f (accepts z))) + 3*(calls accepts (f (accepts z))+1) = 2*z.length+2+1+(2*written (f (accepts z))+3*calls accepts (f (accepts z))) by omega]
      exact t
    · rw [Nat.succ_mul]; omega

theorem executeSafe (n s : Nat) (r bs : Bits) (ok : invariant n s r bs) :
    safe accepts (fits n s) (execute n s r bs) := by
  induction bs generalizing r with
  | nil => exact ok.2.1
  | cons b bs ih =>
    exact safeChain _ _ _ _ ok.2.1.1 (ih _ ok.2.2)

def ticksMax (n s : Nat) := (2*boundQ n s+3)*limitCalls n s

theorem ioTheorem (n s : Nat) (hn : 0 < n) (hs : n ≤ s) (bs : Bits) (len : bs.length = 2^n) :
    ∃ t ≤ ticksMax n s, ∃ c, result (solves n s bs) c ∧
      Path (boundQ n s) (.ready (machine n s bs)) t (.ready (.done c)) := by
  obtain ⟨a,h,k,r⟩ := registers n s hn hs bs len
  have ok : safe accepts (fits n s) (machine n s bs) :=
    safeChain _ _ _ _ a.1 (executeSafe _ _ _ _ h)
  obtain ⟨p,b⟩ := track n s _ ok
  refine ⟨_,?_,_,r,p⟩
  unfold ticksMax
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ k)
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_comm (boundQ n s)]
  omega

#print axioms ioTheorem
end MCSP.Binary
