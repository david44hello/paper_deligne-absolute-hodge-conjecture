# Deligne's Absolute Hodge Conjecture Holds for All Smooth Projective Complex Varieties

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2.00` (with Lean 4 formalization)

**Preprint links:**
- Zenodo Concept DOI (all versions): [https://doi.org/10.5281/zenodo.25167382](https://doi.org/10.5281/zenodo.25167382)
- HexagonMath: [https://hexagonmath.org/2612.01812](https://hexagonmath.org/2612.01812) (`hexagon:2612.01812`)

## Abstract

We prove Deligne's Absolute Hodge Conjecture in its algebraic de Rham formulation (Charles–Schnell Conjecture 25) for every smooth projective complex variety, with simultaneous `2`-adic étale compatibility. Earlier results covered abelian varieties, motivated cycles, and automorphisms fixing `ℚ̄`; arbitrary automorphisms of `ℂ` on general varieties remained open. For any smooth projective variety `X/ℂ`, rational Hodge class `v` on `X`, and `σ ∈ Aut(ℂ)`, we show that the algebraic de Rham conjugate of `v` comes from a unique rational Hodge class on the conjugate variety `X^σ` matching its `2`-adic étale conjugate (odd primes remain open). Our proof combines the arithmetic specialization and dyadic group comparison theorems of OpenAI (December 11, 2026) with a two-embedding comparison over `ℚ(i)`. We extend this to all weight-zero Hodge tensors, deduce Hodge-locus descent over every subfield `k₀ ⊂ ℂ` including `ℚ` (Charles–Schnell Corollary 49), and prove `Aut(ℂ)`-conjugation of algebraic de Rham Mumford–Tate groups.

---

## Preprint (`paper/`)

- [`paper/P_121A_v2.05.pdf`](paper/P_121A_v2.05.pdf) — Frozen `v2.00` manuscript PDF (`30` pages, 4 inline TikZ figures).
- [`paper/deligne_absolute_hodge_v2.00.tex`](paper/deligne_absolute_hodge_v2.00.tex) — Complete standalone LaTeX source (all 4 TikZ figures embedded inline; compiles directly with zero external image files).

---

## Lean 4 Formalization (`lean/` & `comparator/`)

The Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization under `lean/` and `comparator/` verifies **30 mapped Lean 4 declarations** (`lean/CLAIM_MAP.tsv`) checked with `lake comparator` using `nanoda 0.4.32`, with **zero `sorry`**, **zero custom axioms**, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **20 unconditional pure-Mathlib theorems** across Sections 2–5 and Appendix A (`Proofs/Section2Reduction.lean`, `Proofs/Section4DyadicRat.lean`, `Proofs/Section5ActiveFlag.lean`, `Proofs/Section5LociMT.lean`, `Proofs/AppendixPairedFlags.lean`).
- **5 concrete non-vacuity witnesses (`nv_*`)** inhabiting all 5 explicit input structures (`AbsoluteHodgeInput`, `HodgeTensorInput`, `HodgeLociInput`, `MumfordTateInput`, `PairedFlagInput`).
- **5 conditional headline deductions** (`thm_1_1`–`thm_1_4`, `prop_5_1`) deducing Theorems 1.1–1.4 and Proposition 5.1 from their explicit typed input records in `lean/AbsoluteHodge/Defs/Inputs.lean`.
- **Scope boundary:** External geometric realizations and imported analytic specialization theorems remain proved in the paper (see [lean/README.md](lean/README.md) and [lean/CLAIM_MAP.tsv](lean/CLAIM_MAP.tsv) for full per-declaration disclosure).

> **Version & anchor notes:**
> 1. **`v2.00` anchor crosswalk:** `lean/` and `comparator/` are preserved byte-for-byte from the verified `30/30` statement lock; in `v2.00`, the height-budget equation cited as Section 3.3 / Eq. (3.3) in `lean/CLAIM_MAP.tsv` appears in Appendix B (`\eqref{eq:Z11.6}`).
> 2. **Pre-existing tag `v2.01`:** Release tag `v2.00` on `main` ships the `v2.00` preprint together with the full `30/30` Lean 4 formalization (`lean/` & `comparator/`); the pre-existing standalone `v2.01` tag (isolating the dyadic-sampling theorem `DyadicSampling.sharp_dyadic_sampling`) remains preserved untouched in git history.

---

## How to Verify

From the repository root:

```bash
sha256sum -c SHA256SUMS && (
  cd lean &&
  sha256sum -c FROZEN_STATEMENTS_SHA256SUMS &&
  ./scripts/check.sh
)
```

For independent statement comparison against `comparator/Challenge.lean`, see [comparator/README.md](comparator/README.md).

---

## Repository Layout

| Path | Role |
|---|---|
| `paper/` | Frozen `v2.00` preprint PDF (`P_121A_v2.05.pdf`, `30` pages) and standalone LaTeX source (`deligne_absolute_hodge_v2.00.tex`) |
| `lean/` | Lean 4.35.0 formalization (`AbsoluteHodge`, `30/30` declarations), `CLAIM_MAP.tsv`, `FROZEN_STATEMENTS_SHA256SUMS`, `AUDIT.md`, `scripts/check.sh`, `LICENSE` |
| `comparator/` | Lake Comparator challenge (`Challenge.lean`, `comparator.json`, `lakefile.toml`, `README.md`) |
| `SHA256SUMS` | Root SHA-256 manifest for preprint, metadata, and `lean/FROZEN_STATEMENTS_SHA256SUMS` |
| `CITATION.cff` | Citation metadata (`v2.00`, Zenodo Concept DOI `10.5281/zenodo.25167382`) |
| `LICENSE` | Dual-scope license (`All rights reserved` for `paper/`; Apache License 2.0 for `lean/` & `comparator/`) |

---

## License

- **Preprint manuscript (`paper/`):** All rights reserved. Copyright © 2026 Dave Goel (see [LICENSE](LICENSE)).
- **Lean 4 formalization and Lake Comparator files (`lean/`, `comparator/`):** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [lean/LICENSE](lean/LICENSE)).
