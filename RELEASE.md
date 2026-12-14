# MCSP-135 v0.4.0 · Preprint review package

This version is a candidate for a preprint deposit. No DOI is asserted.
The manuscript and source archive belong to the same revision.

## Proposed metadata

| Field | Suggested value |
|---|---|
| Title | Mistake-driven streaming search for small circuits |
| Subtitle | Minimizing a simultaneous isolation certificate |
| Resource | Preprint with accompanying Lean sources |
| Version | 0.4.0 |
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
2094 n L² calls to a fixed two-block Boolean circuit truth language.
Lean verifies exact search, the circuit compiler and its size bound,
the number and total length of queries, and a lossless polynomial-length
binary representation of each retained state. The verified clock bounds
the mixed machine by 2^n times a polynomial in n and s. A finite-control
tape evaluator implements live predictions. The full uniform work-tape
simulation and its scratch bounds remain paper arguments. Additional
sections discuss the mistake rate and conditional implications.

## Files to deposit together

- MCSP-135-preprint-0.4.0.pdf contains the manuscript.
- MCSP-135-source-0.4.0.zip includes the identical PDF, LaTeX, pinned
  Lean toolchain, source, tests, verification report and proof ledger.
- SHA256SUMS-MCSP-135-0.4.0.txt covers both files.

Check the published files against the hashes with the following command.

    sha256sum -c SHA256SUMS-MCSP-135-0.4.0.txt

Unpack the archive, enter its mcsp135-0.4.0 directory and run the
instructions in README.md. For Theorem 7 start with MCSP.binarySearchMachine,
MCSP.Timed.causal, MCSP.Timed.trafficCap and MCSP.compiledSmall.
Compare Timed.tick, provedSearch, Logic.circuitSpec and Snapshot.dump
against the stated resource conventions. Theorem 6 has separate roots
MCSP.endToEnd, MCSP.endToEndSmall and MCSP.fixedWidths.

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
5. Describe Theorems 5–7 as Lean-checked in the specified models.
   A claim of full Turing-machine verification requires both missing
   proofs in AUDIT.md. The lower-bound and cryptographic sections also
   require their own formalizations for a whole-paper verification claim.
