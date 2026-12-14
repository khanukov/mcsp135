# Mistake-driven streaming search for small circuits

[Research draft v0.2.0](paper.pdf) · [LaTeX](paper.tex) · [Proof ledger](AUDIT.md) · [Axiom report](verification.txt)

Theorem 5 is verified in Lean 4.19.0. Given a truth table of length 2^n
and 1 ≤ n ≤ s, the one-symbol algorithm returns a legal circuit code
agreeing everywhere or correctly reports that none exists. Along its
execution every query satisfies explicit field bounds. There are at most
2094 n L² decision queries, where L is the circuit description length.

Start with [MCSP.Streaming.main](MCSP/Online.lean) and the four branches of
[finiteTruth](MCSP/Finite.lean). Oracle answers have explicit finite semantics.
No learner, counting lemma or oracle correctness assumption appears in main.
The reference enumeration of quantified blocks is extremely expensive.
Theorem 1 additionally asserts uniform machine complexity. Its circuit
compilation, time and tape bounds remain paper proofs. No complexity class
separation follows.

## Reproduce

Use Lean 4.19.0 and Lake (Std only), Python 3.10+ and optionally TeX Live.

    lake clean
    bash verify.sh

The script builds all modules with warnings treated as errors, checks
concrete parser and collision examples, reports dependencies for every
named theorem, and runs the Python regressions. To regenerate the paper,
run pdflatex paper.tex twice.

## Archival status

This draft was prepared with AI assistance. It has not been independently
refereed. Confirm the creators, license and relationship to companion work
before a DOI deposit. Archive the PDF and source from the same commit.
