/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AbsoluteHodge.Defs.Core

/-! # Explicit External Input Interfaces for Theorems 1.1–1.4 and Proposition 5.1

Each structure isolates the genuinely external algebraic-geometric, Hodge-theoretic, or
cited (`[Z]`, `[ZY26]`, `[CDK95]`, `[Del70]`, `[DMOS82]`) inputs required by the paper's
main theorems, without assuming any of their conclusions. Non-vacuity of every structure is
proved in the `nv_*` consistency witnesses. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge

open Matrix Finset

/-- Input interface for Theorem 1.1 (Deligne's Absolute Hodge Conjecture and simultaneous
`2`-adic compatibility): packages pullback from a number field `Y/F`, explicit rational Hodge
subspaces `HdgX, HdgXsig, HdgY1, HdgY2`, the positive-definite Hodge--Riemann Gram matrix on
`Hdg^p(Y_2)`, short-graph marker Diophantine approximations for each integral Hodge functional,
and the separated two-embedding active-flag residue measurements on the common arithmetic graph
wire (without assuming `η1 = η2` a priori or embedding the target de Rham equality). -/
structure AbsoluteHodgeInput
    (VX VXsig VY1 VY2 VXdR VXsigdR VY1dR VY2dR VXet VXsiget VY1et VY2et : Type)
    [AddCommGroup VX] [Module ℚ VX]
    [AddCommGroup VXsig] [Module ℚ VXsig]
    [AddCommGroup VY1] [Module ℚ VY1]
    [AddCommGroup VY2] [Module ℚ VY2]
    [AddCommGroup VXdR] [Module ℚ VXdR]
    [AddCommGroup VXsigdR] [Module ℚ VXsigdR]
    [AddCommGroup VY1dR] [Module ℚ VY1dR]
    [AddCommGroup VY2dR] [Module ℚ VY2dR]
    [AddCommGroup VXet] [Module ℚ VXet]
    [AddCommGroup VXsiget] [Module ℚ VXsiget]
    [AddCommGroup VY1et] [Module ℚ VY1et]
    [AddCommGroup VY2et] [Module ℚ VY2et] where
  HdgX : Submodule ℚ VX
  HdgXsig : Submodule ℚ VXsig
  HdgY1 : Submodule ℚ VY1
  HdgY2 : Submodule ℚ VY2
  jB : VY1 →ₗ[ℚ] VX
  jBsig : VY2 →ₗ[ℚ] VXsig
  hjB_hdg : ∀ y ∈ HdgY1, jB y ∈ HdgX
  hjBsig_hdg : ∀ y ∈ HdgY2, jBsig y ∈ HdgXsig
  jDR : VY1dR →ₗ[ℚ] VXdR
  jDRsig : VY2dR →ₗ[ℚ] VXsigdR
  jEt2 : VY1et →ₗ[ℚ] VXet
  jEt2sig : VY2et →ₗ[ℚ] VXsiget
  cX : VX →ₗ[ℚ] VXdR
  cXsig : VXsig →ₗ[ℚ] VXsigdR
  hcXsig_inj : Function.Injective cXsig
  cY1 : VY1 →ₗ[ℚ] VY1dR
  cY2 : VY2 →ₗ[ℚ] VY2dR
  compX : VX →ₗ[ℚ] VXet
  compXsig : VXsig →ₗ[ℚ] VXsiget
  compY1 : VY1 →ₗ[ℚ] VY1et
  compY2 : VY2 →ₗ[ℚ] VY2et
  σdR_X : VXdR →ₗ[ℚ] VXsigdR
  σdR_Y : VY1dR →ₗ[ℚ] VY2dR
  σet2_X : VXet →ₗ[ℚ] VXsiget
  σet2_Y : VY1et →ₗ[ℚ] VY2et
  hcomm_cX : ∀ y : VY1, cX (jB y) = jDR (cY1 y)
  hcomm_cXsig : ∀ y : VY2, cXsig (jBsig y) = jDRsig (cY2 y)
  hcomm_compX : ∀ y : VY1, compX (jB y) = jEt2 (compY1 y)
  hcomm_compXsig : ∀ y : VY2, compXsig (jBsig y) = jEt2sig (compY2 y)
  hcomm_σdR : ∀ y : VY1dR, jDRsig (σdR_Y y) = σdR_X (jDR y)
  hcomm_σet2 : ∀ y : VY1et, jEt2sig (σet2_Y y) = σet2_X (jEt2 y)
  v : VX
  hv_hdg : v ∈ HdgX
  w0 : VY1
  hw0_hdg : w0 ∈ HdgY1
  hpull : jB w0 = v
  N0 : ℕ
  hN0_pos : 0 < N0
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  hG_det : (G.map (algebraMap ℤ ℚ)).det ≠ 0
  hBasis : Fin m → VY2
  hhBasis_hdg : ∀ r : Fin m, hBasis r ∈ HdgY2
  wCoord : Fin m → ℚ_[2]
  alphaInt : Fin m → ℤ_[2]
  hAlpha_eq : ∀ r : Fin m,
    (alphaInt r : ℚ_[2]) = ∑ s : Fin m, (algebraMap ℤ ℚ_[2] (G r s)) * wCoord s
  Bband : ℕ
  hBband_pos : 1 ≤ Bband
  n0 : ℕ
  hShortGraph : ∀ r : Fin m, ∀ n : ℕ, n0 ≤ n →
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      (|a| : ℝ) < (2 : ℝ) ^ ((3 * Bband * n : ℝ) / 2) ∧
      (|b| : ℝ) < (2 : ℝ) ^ ((3 * Bband * n : ℝ) / 2) ∧
      ((2 : ℤ_[2]) ^ (5 * Bband * n) ∣ (a : ℤ_[2]) + (b : ℤ_[2]) * alphaInt r)
  hEt2_match : ∀ q : Fin m → ℚ,
    (∀ r : Fin m, algebraMap ℚ ℚ_[2] (q r) = wCoord r) →
    compY2 (∑ r : Fin m, q r • hBasis r) = σet2_Y (compY1 ((N0 : ℚ) • w0))
  B0 : ℝ
  η1 : ℝ
  η2 : ℝ
  hη1_pos : 0 < η1
  sizeRes1 : ℝ
  sizeRes2 : VY2 → ℝ
  hRes1_formula :
    sizeRes1 = wireFlagSize B0 1 0 η1
      (activeFlagGraphHeight ℚ (cY1 ((N0 : ℚ) • w0)) (cY1 ((N0 : ℚ) • w0))) 0
  hRes2_formula : ∀ w : VY2,
    sizeRes2 w = wireFlagSize B0 1 0 η2
      (activeFlagGraphHeight ℚ (cY2 w) (σdR_Y (cY1 ((N0 : ℚ) • w0)))) 0
  hTwoEmb_resEq : ∀ q : Fin m → ℚ,
    (∀ r : Fin m, algebraMap ℚ ℚ_[2] (q r) = wCoord r) →
    sizeRes1 = sizeRes2 (∑ r : Fin m, q r • hBasis r)

/-- Input interface for Theorem 1.2 (all weight-zero rational Hodge tensors via Poincaré
duality and Künneth direct-summand embedding into a product variety `Z`). -/
structure HodgeTensorInput
    (VZ VZsig VZdR VZsigdR VZet VZsiget : Type)
    [AddCommGroup VZ] [Module ℚ VZ]
    [AddCommGroup VZsig] [Module ℚ VZsig]
    [AddCommGroup VZdR] [Module ℚ VZdR]
    [AddCommGroup VZsigdR] [Module ℚ VZsigdR]
    [AddCommGroup VZet] [Module ℚ VZet]
    [AddCommGroup VZsiget] [Module ℚ VZsiget] where
  A : ℕ
  B : ℕ
  rDeg : Fin A → ℕ
  sDeg : Fin B → ℕ
  dDim : Fin B → ℕ
  nTwist : ℤ
  hs_le : ∀ b : Fin B, sDeg b ≤ 2 * dDim b
  hWeightZero :
    (∑ a : Fin A, (rDeg a : ℤ)) - (∑ b : Fin B, (sDeg b : ℤ)) = 2 * nTwist
  TB : Submodule ℚ VZ
  TB' : Submodule ℚ VZ
  hSplitB : IsCompl TB TB'
  TBsig : Submodule ℚ VZsig
  TBsig' : Submodule ℚ VZsig
  hSplitBsig : IsCompl TBsig TBsig'
  TdR : Submodule ℚ VZdR
  TdR' : Submodule ℚ VZdR
  hSplitdR : IsCompl TdR TdR'
  TdRsig : Submodule ℚ VZsigdR
  TdRsig' : Submodule ℚ VZsigdR
  hSplitdRsig : IsCompl TdRsig TdRsig'
  cZ : VZ →ₗ[ℚ] VZdR
  cZsig : VZsig →ₗ[ℚ] VZsigdR
  hcZsig_inj : Function.Injective cZsig
  hcZ_T : ∀ x ∈ TB, cZ x ∈ TdR
  hcZsig_T : ∀ x ∈ TBsig, cZsig x ∈ TdRsig
  hcZsig_T' : ∀ x ∈ TBsig', cZsig x ∈ TdRsig'
  compZ : VZ →ₗ[ℚ] VZet
  compZsig : VZsig →ₗ[ℚ] VZsiget
  σdR : VZdR →ₗ[ℚ] VZsigdR
  hσdR_T : ∀ y ∈ TdR, σdR y ∈ TdRsig
  σet2 : VZet →ₗ[ℚ] VZsiget
  t : VZ
  ht_mem : t ∈ TB
  tSig : VZsig
  htSig_dR : cZsig tSig = σdR (cZ t)
  htSig_et2 : compZsig tSig = σet2 (compZ t)

/-- Input interface for Theorem 1.3 (`Aut(ℂ/k₀)`-equivariance and `k₀`-descent on a single
fixed family defined over an arbitrary subfield `k₀ ⊂ ℂ`, scoped separately from the
arbitrary-`σ` conjugate-family bijection `hodge_locus_baire_maximality_bijection`):
packages Baire countability of maximal irreducible closed components (allowing disconnected
bases and nested images downstairs) and a distinguished maximal component `W₀` with its
supplied canonical Gröbner stabilizer tuple `grobnerCoeff`. -/
structure HodgeLociInput (X : Type) where
  IsIrredClosed : Set X → Prop
  HL_piece : ℕ → ℕ → Set X
  HL : Set X
  hHL_eq : HL = ⋃ (M : ℕ) (K : ℕ), HL_piece M K
  hBaire : ∀ W : Set X, IsIrredClosed W → W ⊆ HL → ∃ M K : ℕ, W ⊆ HL_piece M K
  hCompCountable : {W : Set X | IsMaxIrredComponent IsIrredClosed HL W}.Countable
  k0 : Subfield ℂ
  act : (ℂ ≃ₐ[k0] ℂ) → Set X → Set X
  hAct_id : ∀ W : Set X, act (AlgEquiv.refl) W = W
  hAct_mul : ∀ σ τ : ℂ ≃ₐ[k0] ℂ, ∀ W : Set X, act (σ.trans τ) W = act τ (act σ W)
  hAct_mono : ∀ σ : ℂ ≃ₐ[k0] ℂ, ∀ W₁ W₂ : Set X, W₁ ⊆ W₂ → act σ W₁ ⊆ act σ W₂
  hAct_irred : ∀ σ : ℂ ≃ₐ[k0] ℂ, ∀ W : Set X, IsIrredClosed W → IsIrredClosed (act σ W)
  hAct_HL : ∀ σ : ℂ ≃ₐ[k0] ℂ, ∀ W : Set X, IsIrredClosed W → W ⊆ HL → act σ W ⊆ HL
  W0 : Set X
  hW0_max : IsMaxIrredComponent IsIrredClosed HL W0
  mCoeff : ℕ
  grobnerCoeff : Fin mCoeff → ℂ
  hGrobner_stab : ∀ σ : ℂ ≃ₐ[k0] ℂ,
    act σ W0 = W0 ↔ ∀ i : Fin mCoeff, σ (grobnerCoeff i) = grobnerCoeff i

/-- Input interface for Theorem 1.4 (pointwise `ℂ`- and `ℚ₂`-stabilizer conjugation of
Mumford--Tate groups): separates the complex Betti scalar extension (`GBC, GBCsig, TBC, TBCsig`)
from the `2`-adic Betti scalar extension (`GB2, GB2sig, TB2, TB2sig`) so `GdR` and `Get2` are
never forced isomorphic, while mapping one common rational Hodge tensor set `S₁ ⊆ TBQ` (and
`S₂ ⊆ TBQsig`) into both realizations via `ιC, ι2`. Zariski-closedness / algebraic-group
identification from `[DMOS82]` and `[Z, Lemma 6.1]` remains external. -/
structure MumfordTateInput
    (GBC GBCsig GdR Gdsig GB2 GB2sig Get2 Gsiget2 : Type)
    (TBQ TBQsig TBC TBCsig TdR Tdsig TB2 TB2sig Tet2 Tsiget2 : Type)
    [Group GBC] [Group GBCsig] [Group GdR] [Group Gdsig]
    [Group GB2] [Group GB2sig] [Group Get2] [Group Gsiget2]
    [MulAction GBC TBC] [MulAction GBCsig TBCsig]
    [MulAction GdR TdR] [MulAction Gdsig Tdsig]
    [MulAction GB2 TB2] [MulAction GB2sig TB2sig]
    [MulAction Get2 Tet2] [MulAction Gsiget2 Tsiget2] where
  cG : GBC ≃* GdR
  cGsig : GBCsig ≃* Gdsig
  compG : GB2 ≃* Get2
  compGsig : GB2sig ≃* Gsiget2
  σGdR : GdR ≃* Gdsig
  σGet2 : Get2 ≃* Gsiget2
  ιC : TBQ → TBC
  ιCsig : TBQsig → TBCsig
  ι2 : TBQ → TB2
  ι2sig : TBQsig → TB2sig
  cT : TBC ≃ TdR
  cTsig : TBCsig ≃ Tdsig
  compT : TB2 ≃ Tet2
  compTsig : TB2sig ≃ Tsiget2
  σTdR : TdR ≃ Tdsig
  σTet2 : Tet2 ≃ Tsiget2
  hc_equiv : ∀ g : GBC, ∀ t : TBC, cG g • cT t = cT (g • t)
  hcsig_equiv : ∀ g : GBCsig, ∀ t : TBCsig, cGsig g • cTsig t = cTsig (g • t)
  hcomp_equiv : ∀ g : GB2, ∀ t : TB2, compG g • compT t = compT (g • t)
  hcompsig_equiv : ∀ g : GB2sig, ∀ t : TB2sig, compGsig g • compTsig t = compTsig (g • t)
  hσdR_equiv : ∀ g : GdR, ∀ t : TdR, σGdR g • σTdR t = σTdR (g • t)
  hσet2_equiv : ∀ g : Get2, ∀ t : Tet2, σGet2 g • σTet2 t = σTet2 (g • t)
  S1 : Set TBQ
  S2 : Set TBQsig
  Φ : TBQ → TBQsig
  hΦ_bij : Set.BijOn Φ S1 S2
  hΦ_dR : ∀ t ∈ S1, σTdR (cT (ιC t)) = cTsig (ιCsig (Φ t))
  hΦ_et2 : ∀ t ∈ S1, σTet2 (compT (ι2 t)) = compTsig (ι2sig (Φ t))

/-- Input interface for Proposition 5.1 (paired flag generation via adapted-basis one-line
witnessing flags `P i`; the geometric suspension detection of `[Z, Lemma 10.10]`, paired-category
arc presentation, and finite-subsystem operator construction of Appendix A remain external). -/
structure PairedFlagInput (k : Type) [Field k] where
  n : ℕ
  F : DecFiltration k (Fin n → k)
  jMin : ℤ
  jMax : ℤ
  hj_le : jMin ≤ jMax
  hFull : F.step jMin = ⊤
  hZero : F.step (jMax + 1) = ⊥
  basis : Fin n → (Fin n → k)
  jump : Fin n → ℤ
  hJump_range : ∀ i : Fin n, jMin ≤ jump i ∧ jump i ≤ jMax
  hAdapted : ∀ r : ℤ, jMin ≤ r → r ≤ jMax + 1 →
    F.step r = Submodule.span k {v | ∃ i : Fin n, r ≤ jump i ∧ v = basis i}
  P : Fin n → DecFiltration k (Fin n → k)
  hP_le : ∀ i : Fin n, ∀ r : ℤ, jMin ≤ r → r ≤ jump i →
    (P i).step r = Submodule.span k {basis i}
  hP_gt : ∀ i : Fin n, ∀ r : ℤ, jump i < r → (P i).step r = ⊥

end AbsoluteHodge
end
