import MCSP.Trace
open MCSP
-- NOT input zero. The output wire is 3.
#guard parse 1 1 [false,true,true,true,true,false,true,false,false,false] 0 == some true
#guard parse 1 1 [false,true,true,true,true,false,true,false,false,false] 1 == some false
-- Forward edge, unused operand, nonzero padding, invalid second AND input.
#guard parse 1 1 [false,true,true,true,true,false,true,true,false,false] 1 == none
#guard parse 1 1 [false,true,true,true,true,false,true,false,false,true] 1 == none
#guard parse 1 1 [false,false,false,false,false,false,false,false,false,true] 1 == none
#guard parse 1 1 [false,true,true,true,false,false,false,false,true,true] 1 == none
#guard parse 1 1 [] 0 == none
-- No common rival, but each coordinate has its own rival.
#guard misses [[true,false]]
    ([false,false],[[false,false],[true,false],[false,true]]) == true
#guard rivals [[[true,false]],[[false,true]]] [[false,true],[true,false]]
    [false,false] [[false,false],[true,false],[false,true]] == true
#guard Streaming.finiteTruth 1 1 (.live [(0,false),(0,true)]) == false
#guard Streaming.finiteTruth 1 1 (.live [(0,true),(1,false)]) == true

-- Fixed-language checks with a tiny existential block. No enumeration
-- of the full matrix block is needed for these concrete examples.
open MCSP.Binary MCSP.Driver
#guard Binary.accepts (encode 1 1 (.live [(0,false),(0,true)])) == false
#guard Binary.accepts (encode 1 1 (.live [(0,true),(1,false)])) == true
def panel0 := List.replicate (K 1 * size 1 1) false
#guard Binary.accepts (encode 1 1 (.finish [] panel0 (List.replicate 10 false))) == true
#guard Binary.accepts (encode 1 1 (.finish [] panel0 (List.replicate 10 true))) == false
#guard (fixed (encode 1 1 (.build [] (.prefixQ 0 [])))).yes == K 1 * size 1 1
#guard (fixed (encode 1 1 (.build [] (.below 0)))).yes == K 1 * size 1 1 + 1
#guard (Driver.trace 1 1 [false,true] 1).1 ==
  Driver.pack 1 1 (.range 0 [] 0 (Streaming.dim 1 1 + 1) (Streaming.rounds 1 1))
#guard (stepBits Binary.accepts 1 1 (pack 1 1 (.wait (.live 0 [] panel0))) [false,true]).1 ==
  pack 1 1 (.wait (.live 1 [] panel0))
#guard (stepBits Binary.accepts 1 1 (pack 1 1 (.wait (.live 1 [] panel0))) [true]).1 ==
  pack 1 1 (.check 2 [(1,true,panel0)])
#guard (stepBits Binary.accepts 1 1 (pack 1 1 (.wait .dead)) [false,true]).2.1 == [true]
#guard (stepBits Binary.accepts 1 1 (pack 1 1 (.wait .dead)) []).1 == pack 1 1 (.halt none)

-- The first request writes one bit per tick, pauses the input, and answers once.
def firstZ := Driver.startBits 1 1
def firstQ := encode 1 1 (.live [])
def portTrace : Nat → Device.State
  | 0 => .ready firstZ [false,true]
  | t+1 => Device.tick 1 1 (portTrace t)
#guard Device.charge (portTrace firstQ.length) == 0
#guard Device.charge (portTrace (firstQ.length+1)) == 1
#guard (match portTrace (firstQ.length+2) with
   | .clear z bs w b => z == firstZ && bs == [false,true] && w.reverse == firstQ && b
   | _ => false)
#guard (match portTrace (2*firstQ.length+3) with
   | .ready z bs => z == (Driver.trace 1 1 [false,true] 1).1 && bs == [false,true]
   | _ => false)

-- Concrete quantified circuits, including malformed words and illegal references.
open MCSP.Logic
def smallQ : Circuit := ⟨1,1,[⟨.join,2,3⟩],4⟩
def xorQ : Circuit := ⟨1,1,[⟨.xor,2,3⟩],4⟩
#guard circuitTruth (Logic.serialize smallQ)
#guard !circuitTruth (Logic.serialize xorQ)
#guard !circuitTruth (Logic.serialize smallQ ++ [true])
#guard !circuitTruth (Logic.serialize ⟨0,0,[⟨.join,2,1⟩],2⟩)
#guard Tape.evaluate xorQ [true] [false] 5
#guard !Tape.evaluate xorQ [true] [true] 5
def shared : F := .bank [O (.pin (.y 0)) (.pin (.u 0))] (A (.reg 0) (.reg 0))
#guard (build 1 1 shared).net.length == 2
#guard circuitTruth (Logic.serialize (build 1 1 shared))
def generated := Emit.runFor 1 1 (Emit.init 1 1 shared) 100
#guard generated.todo.isEmpty && generated.rev.length == 2
#guard (Print.runFor (Print.start smallQ) 60).data == Logic.serialize smallQ
#guard circuitTruth (Logic.serialize (compiler 0 0 (.live [(0,true)])))
#guard !circuitTruth (Logic.serialize (compiler 0 0 (.live [(0,false),(0,true)])))
#guard (compiler 1 1 (.live [(0,false)])).eval (List.replicate 10 false) [false]
#guard !(compiler 1 1 (.live [(0,true)])).eval (List.replicate 10 false) [false]
-- Oversized register and input indices use out-of-range sentinels.
def farPins : F := .bank [(.pin (.y 100000))] (E (.reg 99999) (.pin (.u 123456)))
#guard largest (narrow 1 2 6 farPins) == 6
#guard Logic.serialize (build 1 2 (narrow 1 2 6 farPins)) == Logic.serialize (build 1 2 farPins)
#guard Snapshot.dump (.main (.ready [true] [false])) == Snapshot.dump (.main (.ready [true] []))
#guard Snapshot.dump (.main (.ready [true] [])) != Snapshot.dump (.main (.ready [false] []))
