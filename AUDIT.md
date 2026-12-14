# Proof ledger and adversarial review

Based on the supplied MCSP-135 research sketch. This is a reconstruction
and internal audit, with no independent referee certification.

|Claim|Location or declaration|Scope|
|---|---|---|
|Table archive and cut boundaries|past, decode, success|Lean, arbitrary finite bit lists and natural addresses|
|No premature rejection|survives|Lean, any member agreeing on all remaining positions|
|Exact output relation|exactSearch|Lean, each accepted member iff it matches the input and belongs to the original list|
|Worst-case errors including emptying|budget, mistakes|Lean, cost recurrence, nonempty initial list, positive L, length at most 2^L and Good|
|Concrete full vote|splitCount, voteGood, voteBound|Lean, no shrink hypothesis needed for this exponential implementation|
|Approximate majority and hash selection|Lemmas 2–4|Paper only, Hoeffding and elementary isolation|
|Circuit encoding, PH queries, prefix recovery, tape and gate costs|Sections 1–3|Paper only|
|Sharp realizable rate and conditional transfers|Sections 4–5|Paper only, PRF assumption explicit|

Lean lists store evaluations with multiplicity. They do not track code
identifiers or parse gates. The acceptance relation specifies possible
outputs without implementing bit recovery. The cost recursion mirrors run
but is not a verified instruction counter. The mathematical scan continues
through empty lists using a total builder. The executable run stops on
emptying and success links it to scan. No machine-complexity claim is
kernel checked. The axioms printed locally were propext and Quot.sound only.

## Potential failure modes

* A surviving space may contain no exact witness. See the zero-error
  negative example in section 3. Test membership against the full decoder.
* One shared rival for every matrix is insufficient. With 00,01,10 and
  two coordinate projections, 00 has two different rivals but no joint one.
* The minimum range must be over all lists. A large feasible range alone
  could certify a poor predictor. The zero-disagreement case needs separate handling.
* The original counting route can be bypassed. Even grants of multiplicative
  estimates within 65/64 give a ratio factor at most (65/64)^2 and additive
  error below 1/16. This arithmetic alone supplies no uniform oracle algorithm.
* Anonymous codes with repeated evaluations are weighted separately.
  The finite suite exercises first and final cuts, emptying, duplicates and
  zero-error negatives. Malformed code and length parsing remain paper-only.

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
