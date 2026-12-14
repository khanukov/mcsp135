# Proof ledger for v0.3.0

The main statement is [MCSP.endToEnd](MCSP/Verified.lean). Its input
conditions are 0 < n, n ≤ s and bs.length = 2^n. The predicate integrated
expands to a bounded run from the initial packed state to a halt with empty
input. Success includes legality and bitwise agreement under the parser.
Rejection excludes every legal agreeing code. The resource envelope and
the length of a decoder code have a common polynomial majorant.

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

The first component of each reference above is the file in MCSP/.
[verification.txt](verification.txt) lists fully qualified names.
MCSP.lean contains the initial abstract model. Proof.mcsp is an additional
short-list enumeration reference. The main theorem uses the hash-selected
predictor. The separate checkedSpec result handles malformed table lengths.
The resource bounds on the combined run assume the specified input length.

## What the clocks count

A ready step decodes the packed state and executes one local action. An input
action sees EOF or one bit. A query action sets up the pending bit string.
The write and clear modes leave the stream untouched. The device sends one
bit per step, receives the answer once, clears one bit per step and resumes
from the old state and the reply. A request of b bits costs 2b+3 steps.
Run records a bound at every state, including while a request is split
between the pending bits and the query stack. Only the answer transition
adds one to the call count.

The fixed binary oracle parses unary parameters and a two-bit tag. Its
test inspects individual candidate codes, tuples, matrices and rivals.
The block lengths are polynomial even for malformed requests. No efficiency
claim follows from evaluating the quantified blocks by enumeration.

## Outstanding obligations

1. **Uniform circuit truth.** Implement a compiler from the four tests to
   ordinary quantified Boolean circuit descriptions. Prove correctness
   under existential and universal quantification, polynomial output length
   and polynomial uniform construction time. The code for the archive decoder
   has a proved existence and size bound. This leaves the tests with variable
   code, matrix and challenge bits, and a costed construction procedure.
2. **Work tape.** Refine every local instruction, including state decoding,
   prediction, request generation and re-encoding, to a work-tape computation.
   Bound its scratch space and time. Compose those bounds with the verified
   run to obtain polynomial space and 2^n times polynomial time for Theorem 1.
3. **Further results.** The sharp worst-case mistake rate and conditional
   transfers in Sections 5 and 6 have paper proofs only. The PRF and predictor
   implications explicitly assume their respective antecedents.

## Reproducibility audit

The command bash verify.sh checks 241 explicitly named theorems with
#print axioms and rejects unapproved dependencies. The replay script flattens
the complete module import graph in dependency order to avoid collisions
between private auxiliary names. It recompiles from source and uses
Lean.Environment.replay over a fresh Init and Std environment, checking
the presence of the main roots. Generated declarations marked unsafe or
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
in its model. These drafts make a standalone claim of the best call count
inappropriate. A joint presentation should compare access models, the
construction of the predictor and the size of the quantified tests. Separate
deposits should cross-reference each other and explain the overlap.
