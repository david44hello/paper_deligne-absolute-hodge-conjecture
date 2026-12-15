<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# What to Read

1. **Statements & Interface Boundary (start here):**
   - `AbsoluteHodge/Defs/Core.lean` — pure-Mathlib shared definitions (`wireFlagSize`, `shearMatrix`, `graphSubmodule`, `IsRationalPadic`, `activeFlagGraphHeight`, `tensorStabilizer`, `DecFiltration`, `IsGriffithsTransverse`, `iterCommX`, `iterDerivLin`, `IsMaxIrredComponent`, `singleJumpFiltration`, `kummerSqMap`, `complexConjEquiv`).
   - `AbsoluteHodge/Defs/Inputs.lean` — the 5 explicit external input structures (`AbsoluteHodgeInput`, `HodgeTensorInput`, `HodgeLociInput`, `MumfordTateInput`, `PairedFlagInput`), isolating the abstract hypotheses supplied from outside Lean (including `hShortGraph` and `hTwoEmb_resEq` for Theorem 1.1).
   - `AbsoluteHodge/Paper/Statements.lean` — all 30 public declarations, sharing exact theorem signatures with `../comparator/Challenge.lean`.
   - `CLAIM_MAP.tsv` — 1-to-1 table mapping each paper reference to its Lean declaration, classification (`unconditional` / `non_vacuity` / `headline_given_inputs`), and exact scope note.
   - `FROZEN_STATEMENTS_SHA256SUMS` — pre-proof locked SHA-256 hashes of `Core.lean`, `Inputs.lean`, `Statements.lean`, and `CLAIM_MAP.tsv`.

2. **Proof Modules:**
   - `AbsoluteHodge/Proofs/Section2Reduction.lean` — Propositions 2.1 & 2.2, Section 3.1 wire calculus, Sections 3.2–3.3 seed determinant & height budget.
   - `AbsoluteHodge/Proofs/Section4DyadicRat.lean` — Theorem 4.1 Steps 2–3: Hodge–Riemann Gram rationality, shear graph isomorphism, threshold arithmetic, and the `ℤ_[2]`/`ℚ_[2]` consecutive-determinant rationality engine.
   - `AbsoluteHodge/Proofs/Section5ActiveFlag.lean` — Theorem 5.2 (odd denominator, graph last-coordinate-1 criterion, separated active-flag residue lock) and Theorem 1.2 (Poincaré/Künneth bookkeeping & direct-summand descent).
   - `AbsoluteHodge/Proofs/Section5LociMT.lean` — Lemma 5.3 (`countable_orbit_implies_algebraic`), Theorem 1.3 (maximality bijection assuming mutual preservation of irreducible closed sets and Hodge loci, plus finite-orbit Galois descent), Theorem 1.4 (pointwise Tannakian stabilizer conjugation & block-diagonal projection).
   - `AbsoluteHodge/Proofs/AppendixPairedFlags.lean` — Appendix A.2–A.5 (Kummer splitting, rational-line Taylor separation, operator commutator rigidity & non-circular TeX L1269 loss drop, Griffiths transversality closure, adapted-basis flag reconstruction).
   - `AbsoluteHodge/Proofs/Headlines.lean` — 5 concrete `nv_*` non-vacuity witnesses (including a nonzero rank-1 illustration for `AbsoluteHodgeInput`) and the 5 conditional headline deductions (`thm_1_1`–`thm_1_4`, `prop_5_1`).

3. **Audit & Verification Artifacts:**
   - `AUDIT.md` — machine-generated `#print axioms` table for all 30 mapped declarations.
   - `AUDIT_NOTES.md` — detailed technical audit notes, TeX source anchors (`P_121A_v1.01.tex` full frozen source vs. comment-stripped public copy), and scope clarifications.
   - `PrintAxioms.lean` — standalone axiom-probe file.
   - `scripts/check.sh` and `scripts/audit.py` — verification scripts.
   - `../comparator/README.md`, `../comparator/Challenge.lean`, and `../comparator/comparator.json` — independent statement-comparison target and configuration.
