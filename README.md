# Deligne's Absolute Hodge Conjecture Holds for All Smooth Projective Complex Varieties

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/HLRMB.YHBXF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25574650  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25167382  
**Hexagon:** https://hexagonmath.org/2612.01812  

## Abstract

We prove Deligne's Absolute Hodge Conjecture in its algebraic de Rham formulation (Charles–Schnell Conjecture 25) for every smooth projective complex variety, with simultaneous `2`-adic étale compatibility. Earlier results covered abelian varieties, motivated cycles, and automorphisms fixing `ℚ̄`; arbitrary automorphisms of `ℂ` on general varieties remained open. For any smooth projective variety `X/ℂ`, rational Hodge class `v` on `X`, and `σ ∈ Aut(ℂ)`, we show that the algebraic de Rham conjugate of `v` comes from a unique rational Hodge class on the conjugate variety `X^σ` matching its `2`-adic étale conjugate (odd primes remain open). Our proof combines the arithmetic specialization and dyadic group comparison theorems of OpenAI (December 11, 2026) with a two-embedding comparison over `ℚ(i)`. We extend this to all weight-zero Hodge tensors, deduce Hodge-locus descent over every subfield `k₀ ⊂ ℂ` including `ℚ` (Charles–Schnell Corollary 49), and prove `Aut(ℂ)`-conjugation of algebraic de Rham Mumford–Tate groups.

---

## Preprint (`paper/`)

- `paper/deligne_absolute_hodge_v3.pdf` — Frozen `v3` manuscript PDF (30 pages, 4 inline TikZ figures).
- `paper/deligne_absolute_hodge_v3.tex` — Complete standalone LaTeX source (all 4 TikZ figures embedded inline).
- `lean/`, `comparator/` — Verified Lean 4 formalization companion (pinned at tag [`v2.00`](https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/v2.00/lean); Palomar subset at tag [`v2.01`](https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/v2.01/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/v2.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-18-000023` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000023&version=1 registers 1 selected statement, the scalar dyadic-sampling threshold for Theorem 4.1, on tag https://github.com/david44hello/paper_deligne-absolute-hodge-conjecture/tree/v2.01/lean ). 9 of 30 checked statements are proved unconditionally (four supporting algebraic, graph-isomorphism, countability, and Kummer-path lemmas of Sections 3–5 and Appendix A and five abstract input-record consistency witnesses), and 21 (sixteen supporting reduction, dyadic-rationality, Hodge-locus, stabilizer, and flag-closure lemmas of Sections 2–5 and Appendix A together with the five headline deductions for Theorems 1.1–1.4 and Proposition 5.1) are proved from cited results of Grothendieck, SGA 4, Zhou–Yin, and OpenAI on arithmetic specialization and dyadic comparison together with unformalized own steps of this paper across Propositions 2.1–2.2, Theorems 3.2, 4.1, and 5.2, Sections 5.3–5.5, and Appendices A–C, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional geometric statements of Theorems 1.1–1.4 and Proposition 5.1, the construction of the five geometric input interfaces, and the analytic specialization and Mumford–Tate realizations are not formalized as stated.

## License

- **Preprint manuscript (`paper/`):** All rights reserved. Copyright © 2026 Dave Goel (see [LICENSE](LICENSE)).
- **Lean 4 formalization and Lake Comparator files (`lean/`, `comparator/`):** Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see [lean/LICENSE](lean/LICENSE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 16:39:25 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
