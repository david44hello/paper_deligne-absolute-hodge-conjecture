<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Lean 4 Formalization of *Deligne's Absolute Hodge Conjecture Holds for All Smooth Projective Complex Varieties*

**Manuscript:** *Deligne's Absolute Hodge Conjecture Holds for All Smooth Projective Complex Varieties* (`v1.01`, Zenodo `10.5281/zenodo.25167382` / `v1.01` `10.5281/zenodo.25167383`, `hexagon:2612.01812`).
**Toolchain:** `leanprover/lean4:v4.35.0` with Mathlib (`v4.35.0`).
**License:** All Lean sources, scripts, and documentation under `lean/` and `comparator/` are licensed under the Apache License 2.0 (`lean/LICENSE`).

## What Is Proved vs. External Inputs

This formalization verifies **30 mapped Lean 4 declarations** (`lean/CLAIM_MAP.tsv`) with zero `sorry`, zero custom axioms, and only the three standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **20 unconditional pure-Mathlib theorems** formalizing selected algebraic, analytic, `2`-adic (`ℤ_[2]`, `ℚ_[2]`), field-theoretic (`ℂ ≃ₐ[k₀] ℂ`), pointwise Tannakian stabilizer, and differential-operator / filtration results across Sections 2–5 and Appendix A:
  - **Sections 2–3 (`Proofs/Section2Reduction.lean`):** functorial pullback reduction from a number field with uniqueness by de Rham alone (`Prop. 2.1`); complex-conjugation `(-1)^p` de Rham twist, root-of-unity inversion paired with the `p`-fold multilinear tensor-factor sign `(-1)^p`, and `Aut(ℂ) → Aut(ℂ/ℚ(i))` reduction (`Prop. 2.2`); wire lattice arrow test & unit marker non-hotness `8B < 10B` (`Sec. 3.1`); Lefschetz seed determinant `-D² ≠ 0`, packet-mass lift invariance, and height budget `(3.3)` (`Sec. 3.2–3.3`).
  - **Section 4 (`Proofs/Section4DyadicRat.lean`):** nonsingular Hodge–Riemann Gram rationality criterion (`Thm. 4.1 Step 2`); exact `2 × 2` shear inverse, graph submodule quotient `(R × R)/H(α) ≃ₗ[R] R`, and character orthogonality (`Thm. 4.1 Step 3`); marker threshold arithmetic (`5Bn > 3Bn + 3B/2 + 1`); and the `ℤ_[2]` / `ℚ_[2]` consecutive-determinant Diophantine rationality engine (`Thm. 4.1 Step 3`).
  - **Section 5.1 & 5.3 (`Proofs/Section5ActiveFlag.lean`):** odd least positive common denominator `d ∈ ℤ_[2]ˣ` for `w ∈ ℚ^r ∩ ℤ_[2]^r`, graph last-coordinate-1 criterion `(x, 1) ∈ k·(u, 1) ↔ x = u`, and separated active-flag residue lock without assuming `η₁ = η₂` a priori (`Thm. 5.2`); Poincaré-duality degree/twist identity `R = 2P ≥ 0` and Künneth direct-summand descent without algebraic Künneth projectors (`Thm. 1.2`).
  - **Sections 5.4–5.5 (`Proofs/Section5LociMT.lean`):** unconditional `ℂ`-field-theoretic proof that countable `Aut(ℂ/k₀)`-orbit implies algebraicity over `k₀` (`Lem. 5.3`); arbitrary-`σ` maximality bijection between conjugate families assuming mutual preservation of the relevant irreducible closed sets and Hodge loci (`Thm. 1.3 Step 1`); finite-orbit and characteristic-0 Galois descent (`Thm. 1.3 Step 2`); pointwise Tannakian stabilizer conjugation with separate complex (`GBC`) and `2`-adic (`GB2`) scalar extensions (`Thm. 1.4`); and block-diagonal degree-`j` factor projection (`Thm. 1.4`).
  - **Appendix A (`Proofs/AppendixPairedFlags.lean`):** Kummer path-difference cancellation, rational `1/2` splitting at `ζ = -1`, and power-series leading coefficients (`App. A.2`); rational-line homogeneous degree separation (`App. A.3–A.4`); `r`-fold commutator `ad_X^r(∂_X^r) = r! · id`, negative-loss vanishing on single-jump flags, and non-circular commutator loss-drop `m → m - 1` from the TeX L1269 graph decomposition (`App. A.4`); Griffiths transversality closure (`App. A.4`); and adapted-basis single-line flag reconstruction (`App. A.5`).
- **5 concrete non-vacuity witnesses (`nv_*`):** inhabit all 5 explicit input structures (`AbsoluteHodgeInput` with a genuine nonzero rank-1 witness on a positive band, `HodgeTensorInput`, `HodgeLociInput`, `MumfordTateInput` with non-isomorphic `Multiplicative (ZMod 3)` vs. `Multiplicative ℤ` groups, and `PairedFlagInput`), verifying consistency of each premise package.
- **5 conditional headline deductions (`thm_1_1`–`thm_1_4`, `prop_5_1`):** deduce each formalized headline statement from its explicit input structure in `AbsoluteHodge/Defs/Inputs.lean` by chaining the proved engines above.

**External inputs (outside Lean):** `AbsoluteHodge/Defs/Inputs.lean` packages abstract interface hypotheses rather than encoding the cited algebraic-geometric theorems themselves. In particular, `hShortGraph` and `hTwoEmb_resEq` are substantial inputs to the Lean implication for Theorem 1.1, obtained in the paper using `[Z]` (`[Z, Thm. 12.12]`, `[Z, Prop. 11.2]`, `[Z, Thm. 15.3/15.5]`). The geometric pullback construction (`[ZY26, Cor. 4.2]`), arbitrary-subfield descent to a finitely generated `E₀` (`TeX L472`), Cattani–Deligne–Kaplan algebraicity (`[CDK95]`), regular-singular Riemann–Hilbert (`[Del70]`), Baire category and scheme descent, Tannakian Zariski-closed algebraic-group identification (`[DMOS82]`, `[Z, Lem. 6.1]`), and geometric suspension detection / paired-category arc presentation (`[Z, Lem. 10.10]`, `App. A.5`) remain external to Lean.

## Verification

From `lean/`:

```bash
./scripts/check.sh
```

This checks the frozen statement SHA-256 hashes (`FROZEN_STATEMENTS_SHA256SUMS`), runs the forbidden-construct source scan (`scripts/audit.py --scan`), builds the library with `lake --no-cache build` (without deleting an existing build directory), and verifies `AUDIT.md` against live `#print axioms` output for all 30 declarations in `CLAIM_MAP.tsv`.

For independent statement comparison against `../comparator/Challenge.lean`, see `../comparator/README.md` (`lake comparator` with `../comparator/comparator.json`). For independent proof-term replay of compiled modules, run `lake env leanchecker <Module>`.
