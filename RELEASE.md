# MCSP-135 v0.3.0 · Preprint review package

This version is a candidate for a preprint deposit. No DOI is asserted.
The manuscript and source archive belong to the same revision.

## Proposed metadata

| Field | Suggested value |
|---|---|
| Title | Mistake-driven streaming search for small circuits |
| Subtitle | Minimizing a simultaneous isolation certificate |
| Resource | Preprint with accompanying Lean sources |
| Version | 0.3.0 |
| Draft date | 14 December 2026 |
| Language | English |
| Keywords | Minimum Circuit Size Problem, exact learning, online prediction, isolation, oracle complexity, Lean 4 |
| Repository | https://github.com/khanukov/mcsp135 |
| Attribution in the draft | Research draft coordinated by Dmitry Khanukov |
| Review status | AI-assisted research draft, independent review pending |

## Suggested abstract

We study exact circuit search from a single pass over a truth table.
A deterministic predictor uses a majority list chosen by minimizing
the range of a simultaneous isolation certificate. Each mistake removes
a constant fraction of the surviving descriptions. Archived predictors
allow random access and exact final synthesis. For n input bits and
description length L, the verified binary controller makes at most
2094 n L² calls to a specified two-block decision language. The Lean
development checks the combinatorial argument, the controller and
communication bounds, and existence of a legally encoded polynomial-size
decoder. Uniform compilation to circuit truth and work-tape time and
space bounds are proved on paper. The preprint includes separate
mathematical arguments on the mistake rate and conditional implications.

## Files to deposit together

- MCSP-135-preprint-0.3.0.pdf contains the manuscript.
- MCSP-135-source-0.3.0.zip includes the identical PDF, LaTeX, pinned
  Lean toolchain, source, tests, verification report and proof ledger.
- SHA256SUMS-MCSP-135-0.3.0.txt covers both files.

Check the published files against the hashes with the following command.

    sha256sum -c SHA256SUMS-MCSP-135-0.3.0.txt

Unpack the archive, enter its mcsp135-0.3.0 directory and run the
instructions in README.md. The checked roots are MCSP.endToEnd,
MCSP.endToEndSmall and MCSP.fixedWidths. An independent reader should
compare Device.tick, integrated, Binary.fixed and Gates.encodedDecoder
to Theorem 6 before relying on the scope of the result.

## Before deposit

1. Confirm creator names, order, affiliations, optional ORCIDs and the
   disclosure of AI assistance. The coordinator line is provisional.
2. Choose licenses for the text and the accompanying code. No license
   selection or permission to relicense is inferred from a public repository.
3. Compare MCSP-136 and MCSP-138 and decide whether to consolidate the
   manuscripts. If separate, record related identifiers when available.
4. Select a final immutable commit and record its URL with the deposit.
   Use the actual publication date. Rebuild the PDF and checksums if
   metadata or text changes. Keep any later version under a distinct number.
5. Describe Theorems 5 and 6 as Lean-checked in the specified models.
   A claim of full Turing-machine verification requires both missing
   proofs in AUDIT.md. The lower-bound and cryptographic sections also
   require their own formalizations for a whole-paper verification claim.
