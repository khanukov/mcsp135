# Proof ledger for v0.2.0

The primary declaration is MCSP.Streaming.main in MCSP/Online.lean.
Its only input hypotheses are 0 < n, n ≤ s and bs.length = 2^n.
The output is a conjunction of path compactness, a numerical decision-call
bound, and exact witness or rejection semantics. Standard Lean foundations
are propext, Classical.choice and Quot.sound. The choice dependency comes
from an intermediate proposition-valued oracle interpretation. The final
oracle finiteTruth is executable and finiteCorrect proves equality.
No claim is made of a choice-free derivation.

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

The first part of each declaration reference denotes the source file under
MCSP/. Actual namespaces and axiom lists appear in verification.txt.
MCSP.lean is the original abstract model. Proof.mcsp is a separate short-list
enumeration reference. The final theorem uses the hash-selected predictor
and the explicit predicate finiteTruth. It does not depend on assuming Good.

## Remaining machine-level obligations for Theorem 1

1. Specify a bit serialization for the typed queries and construct a uniform
   compiler to one fixed quantified Boolean circuit language. Prove that its
   circuit evaluation agrees with matrixTest, consistency and the decoder.
2. Verify the compiler size and construction time, including the comparison,
   selection and majority gates. Bound the decoder's gates and work per read.
3. Refine the typed program to a pausable input and a work/query tape with
   explicit small-step semantics. Charge query writes, erasure, traversal and
   updates. Prove polynomial space and N times polynomial total time.
4. Separately formalize the sharp lower rate and the conditional transfers
   in Sections 5 and 6 before describing the entire paper as checked.

The decision tree charges one call per answer. Evaluating finiteTruth by
enumeration on a conventional machine is not a polynomial-time procedure.
Its quantifier domains are represented by lists. The leaf predicates check
individual candidates, tuples and rivals without enumerating version spaces.
No hidden complexity axiom licenses the transition from these predicates to
the costed tape model.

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
|This draft|Ordinary circuits, threshold s, one pass|O(L) builds, O(nL²) second-level bits|N poly(n,s) time, polynomial query length and space, exact witness or rejection|

To replay the block argument, retain a circuit agreeing with all completed
blocks. Merge it with the next block by searching for a bounded circuit
agreeing with the old one on old addresses and with the new bits thereon.
A global witness always qualifies. Induction gives final exactness.
For arbitrary witnesses the block search itself admits existential code
and universal address verification. Oracle level alone is weak evidence
of novelty. With s = 2^ceil(sqrt(n)) the new call bound is subpolynomial
in N, while the block schedule still has N^(1-o(1)) phases on positive
tables. There is no corresponding lower bound on other algorithms.

The candidate contribution is the combination of deterministic simultaneous
isolation, sparse calls and exact stream reconstruction. Approximate halving,
hashing and diagonalization have substantial prior art. Search coverage
was targeted, not exhaustive. The source flags another second-level
construction (MCSP-136). Compare both before claiming priority or submitting
separately. A joint paper is preferable if the resource guarantees coincide.
