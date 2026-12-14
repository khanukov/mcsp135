# Mistake-driven streaming search for small circuits

[Preprint v0.4.0](paper.pdf) · [LaTeX](paper.tex) · [Proof ledger](AUDIT.md) · [Axiom report](verification.txt) · [Deposit notes](RELEASE.md)

How many one-bit oracle answers suffice to reconstruct a small circuit
in a single pass over its truth table? We choose a majority list by
minimizing one hash range shared across all addresses. Every prediction
error removes a constant fraction of the remaining codes. Keeping the
failed predictors lets us reconstruct the input and do a final exact
search. This last check is essential on negative instances.

## Main formal result

Start with [MCSP.binarySearchMachine](MCSP/SnapshotBound.lean) and the
definition of [provedSearch](MCSP/Main.lean). For every 1 ≤ n ≤ s and
every table of N = 2^n bits, the algorithm halts with a legal code of at
most s gates agreeing at every address, or rejects and excludes every such
code. It makes at most **2094 n L²** calls, where L is the length of a
candidate code. Each call is to the same binary language of Boolean
circuits with one existential and one universal block.

The theorem assumes no unproved learning or hashing hypothesis. The
oracle language and its semantics are defined in Lean. The resource
model charges one step for an answer. Enumerating all assignments to
compute that answer directly can be extremely expensive.

| Guarantee | Where to inspect it |
|---|---|
| One pass, input may pause, no lookahead beyond one symbol | [Timed.causal](MCSP/Trace.lean) |
| Correct compilation of every binary request to a legal quantified circuit of polynomial length | [Logic.lowerPoly](MCSP/Reduction.lean) and [Logic.circuitSpec](MCSP/CircuitTruth.lean) |
| Explicit gate generation from an expression, serialization, query writes and erasures | [Emitter](MCSP/Emitter.lean), [Printer](MCSP/Printer.lean) and [CircuitMachine.complete](MCSP/CircuitMachine.lean) |
| Polynomial total query bits sent | [Timed.trafficCap](MCSP/Trace.lean) |
| Finite-control tape evaluation of each live prediction and of individual gate assignments | [Prediction](MCSP/Prediction.lean) and [WorkTape](MCSP/WorkTape.lean) |
| Lossless polynomial-length state encoding excluding unread input | [Snapshot.lossless](MCSP/Snapshot.lean) and [Snapshot.compactDump](MCSP/SnapshotBound.lean) |
| N times a polynomial in n,s transitions, eventually N^(1+o(1)) for s = 2^ceil(sqrt(n)) | [compiledSearch and compiledSmall](MCSP/Main.lean) |
| Legal polynomial-size random-access decoder for the prefix | [Gates](MCSP/Gates.lean) and [Serialize](MCSP/Serialize.lean) |

### Scope of verification

Theorems 5–7 of the preprint specify the checked models. Theorem 7
counts a controller action, emitter action, printer action, port operation
or tape evaluator move as one transition. Constructing the initial
expression, preparing a predictor listing, manipulating immutable lists,
arithmetic and register packing still include compound actions.
The bit bound covers data retained between transitions.

**Theorem 1 has a paper proof of the full work-tape simulation.** Its
uniform local running times and transient scratch bounds remain to be
formalized. Sections 5 and 6 on mistake rates and conditional consequences
are also paper arguments. No complexity class separation is claimed.

## Reproduce

Use Lean 4.19.0 with Lake and Python 3.10 or later. Only Std is required.

    lake clean
    bash verify.sh

The script builds with warnings treated as errors, runs 44 Lean regression
checks, checks the axioms of 482 named theorems, re-elaborates the sources
as one module and replays safe declarations in a fresh Lean environment.
It then runs the finite Python checks. The [proof ledger](AUDIT.md)
describes replay and its limits. For the manuscript run pdflatex paper.tex
twice with a standard TeX Live installation.

## Publication status

This AI-assisted research draft is for review. Companion drafts
[MCSP-136](https://github.com/khanukov/mcsp136) and
[MCSP-138](https://github.com/khanukov/mcsp138) address related problems.
Here the distinguishing feature is minimization of a simultaneous
isolation range and the verified implementation using two quantifier
blocks. We make no claim of priority or optimal query complexity.
