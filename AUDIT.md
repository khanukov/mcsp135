# Proof ledger for v0.4.0

The principal result is [MCSP.binarySearchMachine](MCSP/SnapshotBound.lean).
Its input hypotheses are 0 < n, n ≤ s and a table of exactly 2^n bits.
[provedSearch](MCSP/Main.lean) requires a path from the initial controller
to a halt with empty input. It bounds transitions and actual oracle calls.
The success branch gives validity and bitwise agreement under the parser.
The rejection branch excludes every legal agreeing code. The predicate
Timed.Path checks safeAt at every state, including the endpoints. The same
exponent bounds the state encoding length and the time multiplier.
[Timed.causal and Timed.trafficCap](MCSP/Trace.lean) prove one-symbol
access and the total communication bound for this machine.

The only axioms used are propext, Classical.choice and Quot.sound or
subsets thereof. Choice appears in an intermediate proposition-valued
oracle interpretation. The final finite predicate is explicit and total.
The argument makes no choice-free claim.

| Paper component | Checked declarations | Scope |
|---|---|---|
| Gate evaluator and code legality | Proof.parseTotal, constantValid, inPool | Explicit syntax with zero padding, constants, earlier references and gate count |
| Lemma 2 | Proof.shortMajority, sample, gap | Integer conditional averaging replaces Hoeffding. Votes count multiplicity |
| Lemma 3 | Hash.halfRows, pickMatrix, isolate, completeCert | Simultaneous existence via repeated halving of collision pairs |
| Lemma 3 converse | Hash.tickets, capacity, soundCert, universalBlock | Injection into matrix/image pairs and independent rivals |
| Lemma 4 | Hash.margin, Oracle.powerDistinct, leastGood, Queries.generalLeast | Includes singleton case and preserves distinct code identities |
| Bit recovery | Queries.recoverSpec, bisectSpec, programSpec | Exact prefix and range queries with counters |
| Phase and final synthesis | Streaming.phase, finishSpec, streamSpec | Concrete packed predictor, active intervals, rejection and witness recovery |
| Quantified query semantics | Finite.boundedSpec, finiteCorrect | Four query forms with finite existential and universal ranges and local predicates |
| Size and count | Bounds.compactQueries, boundedMCSP | Field bounds on the executed path and 2094 n L² calls |
| Theorem 5 | Online.main, onlineEq, checkedSpec | One-symbol transitions, complete answer and separate malformed-length handling |
| Binary serialization | Codec.encoding, compiled | Round-trip for compact queries and surjectivity of padded blocks |
| Binary oracle | Blocks.twoBlocks, blocksCorrect, interface, bitSearch | One language, pointwise equality to finiteTruth and a bound on written bits |
| Protocol and state | Registers.registers, Tape.ioTheorem | Persistent registers and a separate port simulation of the decision tree |
| Decoder gate count | Gates.randomAccess | A panel costs P = Ks + 2K² gates. Each cut adds at most P + 4n + 8 gates |
| Concrete decoder code | Serialize.serialize, encodedDecoder, decoderLength | Numbers legal operands, adds zero padding and proves exact parsing for every address |
| Control flow | Controller.direct, Memory.memory, machineSpec | First-order modes, live configuration invariant, binary control records, query count and termination |
| Combined trace | Integrated.one, iterate, complete | Every write and erasure on the binary controller run, with bounds throughout |
| Polynomial and subpower bounds | Growth.polyEnvelope, subpower, Verified.squareBound | Explicit arithmetic including the specialization r = ceil(sqrt(n)), s = 2^r |
| Theorem 6 | Verified.endToEnd, endToEndSmall, fixedWidths | Exact answer, combined run, polynomial resources, bit-coded decoder and block widths on arbitrary strings |
| Symbolic tests | Interpreter.parseSpec, Threshold.panelSpec, Matrix.judgeSpec | Operands, validity, threshold votes and independent rivals on variable bits |
| Zero-row padding | Padding.rangeSpec, Layout.normalSpec, Layout.matrixSpec | Reduces a range query to an exact row count and proves each resulting block semantics |
| Quantified circuits | Flatten.emitSpec, CircuitTruth.circuitSpec, compilerCorrect | Two constants, quantified input wires, legal earlier references, canonical binary serialization |
| Polynomial size | PriceBound.matrixCost, CircuitTruth.compilerSize, Reduction.lowerPoly | Expression, gate and bit bounds. The reduction covers every string parsed by the total binary interface |
| Executed compiler | Narrow.narrowBuild, Emitter.builds, Printer.progress, CircuitMachine.compileRun | Clipping preserves the exact emitted net. Stack generation, register scans, printing and port operations are counted |
| Finite-control evaluator | WorkTape.circuitRun, Main.gateVerifier, Prediction.compute | Work-head movements and cells on an explicit instruction stream for each assignment or prediction |
| Timed search | Prediction.simulate, Main.compiledSearch, compiledSmall | Live predictions are replaced by tape executions along the actual controller path |
| Storage | Footprint.costedSearch, BitSpace.scalarBound, Snapshot.lossless, SnapshotBound.compactDump | Bounds both field counts and values. A concrete unary-token binary dump retains every field outside the unread stream |
| Theorem 7 | SnapshotBound.binarySearchMachine, Trace.causal, Trace.trafficCap | Exact search with a fixed two-block circuit truth oracle, one-bit access, polynomial retained bits, polynomial total query length and N times polynomial transitions |

The first component of each reference above is the file in MCSP/.
[verification.txt](verification.txt) lists fully qualified names.
MCSP.lean contains the initial abstract model. Proof.mcsp is an additional
short-list enumeration reference. The main theorem uses the hash-selected
predictor. The separate checkedSpec result handles malformed table lengths.
The resource bounds on the combined run assume the specified input length.

## What the clocks count

In Theorem 6 the binary controller writes and erases one bit at a time.
A b-bit request costs 2b+3 steps. Its fixed language parses unary parameters
and a two-bit tag, and interprets four families of tests. The block lengths
are polynomial even for malformed requests.

Theorem 7 compiles those tests to one circuit language. The legality check
requires the exact serialization of a circuit, earlier references and
a valid output. For a valid circuit the answer is an existential assignment
followed by universal agreement on the designated wire. This finite
functional interpretation is the only oracle used at the port. The
implementation charges a single oracle answer and counts every bit written
and erased. It does not run the exponential reference enumerator locally.

For D expression nodes the emitter uses at most D(D+6) stack steps.
A b-bit circuit with g gates needs at most b+4g+5 printer steps.
For a listing with a total of w wires, the evaluator uses at most w
work cells and w(6w+3)+w+2 steps. A live prediction pauses the input
until the evaluator halts. On any nonempty suffix Timed.causal lets the
step run on the first bit alone and append the remaining bits unchanged.
The remaining input after this isolated step is empty or that same bit.

Each retained state has a binary dump. Snapshot.record tags constructors,
preserves list boundaries and includes both halves of the work tape.
Snapshot.dump assigns a unary string with a terminating zero to each
token. For J slots and maximum scalar M the length is at most (J+1)(M+32).
The dump together with the unread stream is injective. This bound does
not measure scratch used internally while computing the next state.

## Outstanding obligations

1. **Uniform local time.** The matrix expression and initial prediction
   listing are built in compound operations. A finite-alphabet implementation
   must generate them from the packed state with a polynomial clock.
   The formal gate emitter starts from a completed expression. The formal
   evaluator starts with a completed listing.
2. **Whole-client tape simulation.** Implement arithmetic, packing, decoding,
   register and list operations, and all temporary copies on bounded work
   storage. Prove a uniform polynomial overhead per action including
   initialization and final output, then compose with the run in Theorem 7.
   The retained-state encoding and per-evaluator tape bounds alone do not
   prove this scratch and time claim for Theorem 1.
3. **Additional paper results.** The sharp mistake rate and conditional
   transfers in Sections 5 and 6 have paper proofs only. The PRF and predictor
   implications explicitly assume their respective antecedents.

## Reproducibility audit

The command bash verify.sh checks 482 explicitly named theorems with
#print axioms and rejects unapproved dependencies. The replay script flattens
the complete module import graph in dependency order to avoid collisions
between private auxiliary names. It recompiles from source and uses
Lean.Environment.replay over a fresh Init and Std environment, checking
the presence of the main roots. Lean 4.19 stores the regenerated nested
recursor MCSP.Logic.F.rec_1 in the kernel index alone during replay.
Replay.lean compares its complete recursor information directly there
against the compiled declaration and fails on absence or inequality.
Generated declarations marked unsafe or
partial are excluded by this second pass. Their count is reported. The
source audit rejects unsafe or partial declarations in the proof files.
Replay uses the Lean kernel of the pinned toolchain, so it supplies no
independent implementation of type theory. The tests in Regression.lean
and checks.py are additional examples and do not enter the proof.

## Falsification cases

* Mere survival is insufficient. The majority of 100, 010 and 001 is 000,
  a zero-mistake negative instance of the abstract problem.
* For 00, 01, 10 and the two coordinate projections, 00 has a rival under
  each projection but no common rival. Regression.lean checks this distinction.
* A large feasible hash range alone gives no useful accuracy guarantee.
  The range query asks about existence up to a midpoint.
* The singleton branch avoids using a positive lower bound on floor(5m/8).
* Program-level examples exercise padding, a forward edge, a reserved unary
  operand, invalid binary references, and contradictory exception histories.
  The Python regressions exercise finite full voting and tiny isolation tests.
  These examples are separate from kernel proofs.

## Prior art and publication risk

|Work|Access and task|Interactions|Local cost and scope|
|---|---|---|---|
|[Bshouty et al.](https://www.cs.upc.edu/~gavalda/papers/OraclesAndQueries.pdf)|Randomized exact learning, NP and equivalence queries|Polynomial, global counterexamples|Expected polynomial time, larger hypotheses allowed|
|[McKay–Murray–Williams, Algorithm 1](https://people.csail.mit.edu/rrw/MCSP-MKTP-stoc19.pdf)|One pass, threshold s, also oracle circuits|Blocks of 100 s log s bits, short third-level reduction|Near-linear in s space and query length up to logs, near-linear in table length times a size factor|
|This draft|Ordinary circuits, threshold s, one pass|O(L) builds, O(nL²) binary oracle answers|N poly(n,s) time, polynomial query length and space, exact witness or rejection|

To replay the block argument, retain a circuit agreeing with all completed
blocks. Merge it with the next block by searching for a bounded circuit
agreeing with the old one on old addresses and with the new bits thereon.
A global witness always qualifies. Induction gives final exactness.
For arbitrary witnesses the block search itself admits existential code
and universal address verification. Oracle level alone is weak evidence
of novelty. With s = 2^ceil(sqrt(n)) the new call bound is subpolynomial
in N, while the block schedule still has N^(1-o(1)) phases on positive
tables. There is no corresponding lower bound on other algorithms.

The most specific candidate contribution is minimization of a shared
isolation range over voting lists, including the exact binary implementation
and resource analysis. The literature review was targeted. It establishes
no priority claim. The isolation idea is related to Sipser's 1983 work
and approximate counting.

## Companion drafts

[MCSP-136](https://github.com/khanukov/mcsp136) also studies sparse
second-level queries with voting panels. [MCSP-138](https://github.com/khanukov/mcsp138)
uses a proper median predictor and reports a deterministic O(L²) call bound
with three quantifier blocks in its model. These drafts make a standalone claim of the best call count
inappropriate. A joint presentation should compare access models, the
construction of the predictor and the size of the quantified tests. Separate
deposits should cross-reference each other and explain the overlap.
