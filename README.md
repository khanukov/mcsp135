# Mistake-driven streaming search for small circuits

[Preprint v0.3.0](paper.pdf) · [LaTeX](paper.tex) · [Proof ledger](AUDIT.md) · [Axiom report](verification.txt) · [Deposit notes](RELEASE.md)

MCSP-135 studies how many one-bit oracle answers suffice to reconstruct
an exact size-bounded circuit in a single pass over a truth table.
The algorithm selects a majority list by minimizing one hash range that
works simultaneously for every address. Each mistake removes a constant
fraction of the remaining codes. An archive of the failed predictions
supports the final exact search, including on negative inputs.

## Checked in Lean 4.19.0

Start with [MCSP.endToEnd](MCSP/Verified.lean). For every 1 ≤ n ≤ s and
every 2^n-bit table the binary controller returns a valid circuit of at
most s gates or establishes that no such code exists. It assumes no learner,
hashing conjecture, supplied oracle correctness proof or complexity separation.

| Guarantee | Where to inspect it |
|---|---|
| At most 2094 n L² calls, with L the length of one code | [Online](MCSP/Online.lean) and [Integrated](MCSP/Integrated.lean) |
| A single specified binary language with an existential and a universal block, polynomial widths on all strings | [Blocks](MCSP/Blocks.lean) and [Verified](MCSP/Verified.lean) |
| One execution with paused input, explicit query writes and erasures, polynomial stored payload and at most 5(2^n + E) steps | [Device.tick and Device.complete](MCSP/Integrated.lean) |
| A legally encoded random-access decoder with a polynomial gate and bit bound | [Gates](MCSP/Gates.lean) and [Serialize](MCSP/Serialize.lean) |
| For s = 2^ceil(sqrt(n)) and each fixed natural m, eventually E^m < 2^n | [Growth](MCSP/Growth.lean) and [endToEndSmall](MCSP/Verified.lean) |

E is the explicit polynomially bounded sum in Growth.envelope. A controller
instruction can do local computation such as decoding a register or evaluating
a predictor. The clock counts these as single steps. The oracle answers a
specified finite predicate in one step. Exhaustive enumeration implements
its mathematical semantics and is extremely expensive.

Theorems 5 and 6 use these conventions. **Theorem 1 still has a paper proof
for the uniform circuit compiler and work-tape costs.** Sections 5 and 6
of the manuscript contain further mathematical arguments outside the Lean
development. This work establishes no separation of complexity classes.

## Reproduce

Use the pinned Lean 4.19.0 toolchain with Lake and Python 3.10 or later.
The project imports Std and uses no external Lean packages.

    lake clean
    bash verify.sh

The script builds with warnings treated as errors, runs 26 Lean regression
checks, audits the axioms of all explicitly named theorems, re-elaborates the
sources as a single module and replays its safe declarations in a fresh
Lean environment. It then runs the Python checks. Replay uses the same
Lean kernel. The [proof ledger](AUDIT.md) explains its coverage and limits.
For the manuscript run pdflatex paper.tex twice with a standard TeX Live installation.

## Publication status

This AI-assisted research draft is for review. The companion drafts
[MCSP-136](https://github.com/khanukov/mcsp136) and
[MCSP-138](https://github.com/khanukov/mcsp138) address related search
problems. The distinguishing feature here is the minimum simultaneous
isolation range and the verified binary implementation. The release notes
list the remaining scientific and authorship decisions before a DOI deposit.
