# Mistake-driven streaming search for small circuits

[Research draft](paper.pdf) · [LaTeX](paper.tex) · [Verification and audit](AUDIT.md)

A deterministic one-pass search-MCSP reduction using simultaneous isolation
to select approximate majorities. Theorem 1 concerns a polynomial hierarchy
oracle. No P versus NP separation is claimed.

## Reproduce

Use Lean 4.19.0 with Lake (Std only), Python 3.10+ and optionally TeX Live.

    lake build
    lake env lean -DwarningAsError=true MCSP.lean
    python3 checks.py
    pdflatex paper.tex
    pdflatex paper.tex

The Lean file checks the streaming core, including exact voting as an
exponential reference. The polynomial oracle reduction is a paper proof.
See AUDIT.md before citing. This snapshot is a research draft with AI-assisted
proof reconstruction and code. Human review and publication approval pending.

## Archival release

Confirm creators, license and overlap with any companion manuscript before
deposit. Use the reviewed PDF and a source archive from the same commit.
Record the Git hash, version and verification output. Cite a DOI only after
assignment. No license grant or external publication is implied by this draft.
