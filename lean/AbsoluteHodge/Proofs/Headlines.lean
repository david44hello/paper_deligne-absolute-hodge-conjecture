/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AbsoluteHodge.Defs.Core
public import AbsoluteHodge.Defs.Inputs
import AbsoluteHodge.Proofs.Section2Reduction
import AbsoluteHodge.Proofs.Section4DyadicRat
import AbsoluteHodge.Proofs.Section5ActiveFlag
import AbsoluteHodge.Proofs.Section5LociMT
import AbsoluteHodge.Proofs.AppendixPairedFlags

/-! # Non-Vacuity Witnesses & Main Headline Theorem Deductions (Theorems 1.1–1.4 & Proposition 5.1) -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Proofs.Headlines

open Finset

theorem nv_absolute_hodge_input_proof :
    Nonempty (AbsoluteHodgeInput ℚ ℚ ℚ ℚ ℚ ℚ ℚ ℚ ℚ ℚ ℚ ℚ) := by
  refine ⟨{
    HdgX := ⊤
    HdgXsig := ⊤
    HdgY1 := ⊤
    HdgY2 := ⊤
    jB := LinearMap.id
    jBsig := LinearMap.id
    hjB_hdg := fun _ _ => trivial
    hjBsig_hdg := fun _ _ => trivial
    jDR := LinearMap.id
    jDRsig := LinearMap.id
    jEt2 := LinearMap.id
    jEt2sig := LinearMap.id
    cX := LinearMap.id
    cXsig := LinearMap.id
    hcXsig_inj := Function.injective_id
    cY1 := LinearMap.id
    cY2 := LinearMap.id
    compX := LinearMap.id
    compXsig := LinearMap.id
    compY1 := LinearMap.id
    compY2 := LinearMap.id
    σdR_X := LinearMap.id
    σdR_Y := LinearMap.id
    σet2_X := LinearMap.id
    σet2_Y := LinearMap.id
    hcomm_cX := fun _ => rfl
    hcomm_cXsig := fun _ => rfl
    hcomm_compX := fun _ => rfl
    hcomm_compXsig := fun _ => rfl
    hcomm_σdR := fun _ => rfl
    hcomm_σet2 := fun _ => rfl
    v := 1
    hv_hdg := trivial
    w0 := 1
    hw0_hdg := trivial
    hpull := rfl
    N0 := 1
    hN0_pos := Nat.one_pos
    m := 1
    G := !![1]
    hG_det := by simp
    hBasis := fun _ => 1
    hhBasis_hdg := fun _ => trivial
    wCoord := fun _ => 1
    alphaInt := fun _ => 1
    hAlpha_eq := fun r => by fin_cases r; simp
    Bband := 1
    hBband_pos := le_rfl
    n0 := 1
    hShortGraph := fun _ n hn => by
      refine ⟨-1, 1, Or.inr one_ne_zero, ?_, ?_, ?_⟩
      · have hpos : (0 : ℝ) < (3 * (1 : ℕ) * n : ℝ) / 2 := by
          have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          push_cast; linarith
        have hlt : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((3 * (1 : ℕ) * n : ℝ) / 2) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hpos
        simpa using hlt
      · have hpos : (0 : ℝ) < (3 * (1 : ℕ) * n : ℝ) / 2 := by
          have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          push_cast; linarith
        have hlt : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ ((3 * (1 : ℕ) * n : ℝ) / 2) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hpos
        simpa using hlt
      · simp
    hEt2_match := fun q hq => by
      have hq0 : q 0 = 1 := by
        apply (algebraMap ℚ ℚ_[2]).injective
        simpa using hq 0
      simp [hq0]
    B0 := 2
    η1 := 1
    η2 := 1
    hη1_pos := zero_lt_one
    sizeRes1 := wireFlagSize 2 1 0 1 (activeFlagGraphHeight ℚ (1 : ℚ) (1 : ℚ)) 0
    sizeRes2 := fun w => wireFlagSize 2 1 0 1 (activeFlagGraphHeight ℚ w (1 : ℚ)) 0
    hRes1_formula := by simp
    hRes2_formula := fun _ => by simp
    hTwoEmb_resEq := fun q hq => by
      have hq0 : q 0 = 1 := by
        apply (algebraMap ℚ ℚ_[2]).injective
        simpa using hq 0
      simp [hq0]
  }⟩

theorem nv_hodge_tensor_input_proof :
    Nonempty (HodgeTensorInput ℚ ℚ ℚ ℚ ℚ ℚ) := by
  refine ⟨{
    A := 0
    B := 0
    rDeg := Fin.elim0
    sDeg := Fin.elim0
    dDim := Fin.elim0
    nTwist := 0
    hs_le := fun b => Fin.elim0 b
    hWeightZero := by simp
    TB := ⊤
    TB' := ⊥
    hSplitB := isCompl_top_bot
    TBsig := ⊤
    TBsig' := ⊥
    hSplitBsig := isCompl_top_bot
    TdR := ⊤
    TdR' := ⊥
    hSplitdR := isCompl_top_bot
    TdRsig := ⊤
    TdRsig' := ⊥
    hSplitdRsig := isCompl_top_bot
    cZ := LinearMap.id
    cZsig := LinearMap.id
    hcZsig_inj := Function.injective_id
    hcZ_T := fun _ _ => trivial
    hcZsig_T := fun _ _ => trivial
    hcZsig_T' := fun _ hx => hx
    compZ := LinearMap.id
    compZsig := LinearMap.id
    σdR := LinearMap.id
    hσdR_T := fun _ _ => trivial
    σet2 := LinearMap.id
    t := 1
    ht_mem := trivial
    tSig := 1
    htSig_dR := rfl
    htSig_et2 := rfl
  }⟩

theorem nv_hodge_loci_input_proof :
    Nonempty (HodgeLociInput Unit) := by
  refine ⟨{
    IsIrredClosed := fun W => W = Set.univ
    HL_piece := fun _ _ => Set.univ
    HL := Set.univ
    hHL_eq := by ext x; simp
    hBaire := fun _ _ _ => ⟨0, 0, Set.subset_univ _⟩
    hCompCountable := (Set.countable_singleton Set.univ).mono (fun _ hW => hW.1)
    k0 := ⊥
    act := fun _ W => W
    hAct_id := fun _ => rfl
    hAct_mul := fun _ _ _ => rfl
    hAct_mono := fun _ _ _ h => h
    hAct_irred := fun _ _ h => h
    hAct_HL := fun _ _ _ h => h
    W0 := Set.univ
    hW0_max := ⟨rfl, subset_rfl, fun _ hW' _ _ => hW'⟩
    mCoeff := 0
    grobnerCoeff := Fin.elim0
    hGrobner_stab := fun _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  }⟩

theorem nv_mumford_tate_input_proof :
    Nonempty (MumfordTateInput
      (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))
      (Multiplicative ℤ) (Multiplicative ℤ)
      (Multiplicative ℤ) (Multiplicative ℤ)
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit) := by
  refine ⟨{
    cG := MulEquiv.refl _
    cGsig := MulEquiv.refl _
    compG := MulEquiv.refl _
    compGsig := MulEquiv.refl _
    σGdR := MulEquiv.refl _
    σGet2 := MulEquiv.refl _
    ιC := id
    ιCsig := id
    ι2 := id
    ι2sig := id
    cT := Equiv.refl _
    cTsig := Equiv.refl _
    compT := Equiv.refl _
    compTsig := Equiv.refl _
    σTdR := Equiv.refl _
    σTet2 := Equiv.refl _
    hc_equiv := fun _ _ => rfl
    hcsig_equiv := fun _ _ => rfl
    hcomp_equiv := fun _ _ => rfl
    hcompsig_equiv := fun _ _ => rfl
    hσdR_equiv := fun _ _ => rfl
    hσet2_equiv := fun _ _ => rfl
    S1 := ∅
    S2 := ∅
    Φ := id
    hΦ_bij := Set.bijOn_empty id
    hΦ_dR := fun _ ht => False.elim ht
    hΦ_et2 := fun _ ht => False.elim ht
  }⟩

theorem nv_paired_flag_input_proof :
    Nonempty (PairedFlagInput ℚ) := by
  refine ⟨{
    n := 0
    F := singleJumpFiltration ℚ (Fin 0 → ℚ) 0
    jMin := 0
    jMax := 0
    hj_le := le_rfl
    hFull := by simp [singleJumpFiltration]
    hZero := by simp [singleJumpFiltration]
    basis := Fin.elim0
    jump := Fin.elim0
    hJump_range := fun i => Fin.elim0 i
    hAdapted := fun r _ _ => by
      ext v
      have hv : v = 0 := Subsingleton.elim v 0
      subst hv
      by_cases hr : r ≤ 0 <;> simp [singleJumpFiltration, hr]
    P := Fin.elim0
    hP_le := fun i => Fin.elim0 i
    hP_gt := fun i => Fin.elim0 i
  }⟩

theorem thm_1_1_absolute_hodge_and_2adic_proof
    {VX VXsig VY1 VY2 VXdR VXsigdR VY1dR VY2dR VXet VXsiget VY1et VY2et : Type}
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
    [AddCommGroup VY2et] [Module ℚ VY2et]
    (inp : AbsoluteHodgeInput VX VXsig VY1 VY2 VXdR VXsigdR VY1dR VY2dR VXet VXsiget VY1et VY2et) :
    IsRationalPadicVec inp.wCoord ∧
    (∃ vsig : VXsig,
      vsig ∈ inp.HdgXsig ∧
      inp.cXsig vsig = inp.σdR_X (inp.cX inp.v) ∧
      inp.compXsig vsig = inp.σet2_X (inp.compX inp.v) ∧
      ∀ v' : VXsig, inp.cXsig v' = inp.σdR_X (inp.cX inp.v) → v' = vsig) := by
  have hFunc : ∀ r : Fin inp.m,
      IsRationalPadic (∑ s : Fin inp.m, (algebraMap ℤ ℚ_[2] (inp.G r s)) * inp.wCoord s) := by
    intro r
    rw [← inp.hAlpha_eq r]
    exact Proofs.Section4DyadicRat.dyadic_consecutive_determinant_rationality_proof
      (inp.alphaInt r) inp.Bband inp.n0 inp.hBband_pos (inp.hShortGraph r)
  have hwRat : IsRationalPadicVec inp.wCoord :=
    Proofs.Section4DyadicRat.hodge_riemann_gram_rationality_criterion_proof
      inp.G inp.hG_det inp.wCoord hFunc
  choose q hq using hwRat
  set w : VY2 := ∑ r : Fin inp.m, q r • inp.hBasis r
  have hw_hdg : w ∈ inp.HdgY2 :=
    Submodule.sum_mem inp.HdgY2 (fun r _ => inp.HdgY2.smul_mem (q r) (inp.hhBasis_hdg r))
  have hdR_w : inp.cY2 w = inp.σdR_Y (inp.cY1 ((inp.N0 : ℚ) • inp.w0)) :=
    (Proofs.Section5ActiveFlag.odd_denominator_saturated_line_and_dr_lock_proof.{0, 0, 0, 0, 0}.2.2
      inp.B0 inp.η1 inp.η2 inp.sizeRes1 (inp.sizeRes2 w)
      (inp.cY1 ((inp.N0 : ℚ) • inp.w0)) (inp.cY2 w) (inp.σdR_Y (inp.cY1 ((inp.N0 : ℚ) • inp.w0)))
      inp.hη1_pos inp.hRes1_formula (inp.hRes2_formula w) (inp.hTwoEmb_resEq q hq)).1
  have het2_w : inp.compY2 w = inp.σet2_Y (inp.compY1 ((inp.N0 : ℚ) • inp.w0)) :=
    inp.hEt2_match q hq
  have hN0_ne : (inp.N0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt inp.hN0_pos)
  set w0sig : VY2 := (inp.N0 : ℚ)⁻¹ • w
  have hw0sig_hdg : w0sig ∈ inp.HdgY2 := inp.HdgY2.smul_mem _ hw_hdg
  have hdR_w0sig : inp.cY2 w0sig = inp.σdR_Y (inp.cY1 inp.w0) := by
    simp only [w0sig, map_smul]
    rw [hdR_w, map_smul, map_smul, inv_smul_smul₀ hN0_ne]
  have het2_w0sig : inp.compY2 w0sig = inp.σet2_Y (inp.compY1 inp.w0) := by
    simp only [w0sig, map_smul]
    rw [het2_w, map_smul, map_smul, inv_smul_smul₀ hN0_ne]
  have hPull :=
    Proofs.Section2Reduction.pullback_reduction_from_number_field_proof
      inp.jB inp.jBsig inp.jDR inp.jDRsig inp.jEt2 inp.jEt2sig
      inp.cX inp.cXsig inp.hcXsig_inj inp.cY1 inp.cY2
      inp.compX inp.compXsig inp.compY1 inp.compY2
      inp.σdR_X inp.σdR_Y inp.σet2_X inp.σet2_Y
      inp.hcomm_cX inp.hcomm_cXsig inp.hcomm_compX inp.hcomm_compXsig
      inp.hcomm_σdR inp.hcomm_σet2
      inp.v inp.w0 inp.hpull w0sig hdR_w0sig het2_w0sig
  rcases hPull with ⟨vsig, hvdR, hvet2, hvuniq⟩
  have hvsig_eq : inp.jBsig w0sig = vsig := by
    apply hvuniq
    calc inp.cXsig (inp.jBsig w0sig)
        = inp.jDRsig (inp.cY2 w0sig) := inp.hcomm_cXsig w0sig
      _ = inp.jDRsig (inp.σdR_Y (inp.cY1 inp.w0)) := by rw [hdR_w0sig]
      _ = inp.σdR_X (inp.jDR (inp.cY1 inp.w0)) := inp.hcomm_σdR _
      _ = inp.σdR_X (inp.cX (inp.jB inp.w0)) := by rw [← inp.hcomm_cX]
      _ = inp.σdR_X (inp.cX inp.v) := by rw [inp.hpull]
  refine ⟨fun r => ⟨q r, hq r⟩, ⟨vsig, ?_, hvdR, hvet2, hvuniq⟩⟩
  rw [← hvsig_eq]
  exact inp.hjBsig_hdg w0sig hw0sig_hdg

theorem thm_1_2_weight_zero_hodge_tensors_proof
    {VZ VZsig VZdR VZsigdR VZet VZsiget : Type}
    [AddCommGroup VZ] [Module ℚ VZ]
    [AddCommGroup VZsig] [Module ℚ VZsig]
    [AddCommGroup VZdR] [Module ℚ VZdR]
    [AddCommGroup VZsigdR] [Module ℚ VZsigdR]
    [AddCommGroup VZet] [Module ℚ VZet]
    [AddCommGroup VZsiget] [Module ℚ VZsiget]
    (inp : HodgeTensorInput VZ VZsig VZdR VZsigdR VZet VZsiget) :
    let P : ℤ := inp.nTwist + ∑ b : Fin inp.B, (inp.dDim b : ℤ)
    let R : ℤ := (∑ a : Fin inp.A, (inp.rDeg a : ℤ)) +
      ∑ b : Fin inp.B, ((2 * inp.dDim b - inp.sDeg b : ℕ) : ℤ)
    R = 2 * P ∧ 0 ≤ P ∧
    (∃ tSig : VZsig, tSig ∈ inp.TBsig ∧
      inp.cZsig tSig = inp.σdR (inp.cZ inp.t) ∧
      inp.compZsig tSig = inp.σet2 (inp.compZ inp.t) ∧
      ∀ t' : VZsig, inp.cZsig t' = inp.σdR (inp.cZ inp.t) → t' = tSig) := by
  have hDeg := Proofs.Section5ActiveFlag.poincare_kunneth_weight_zero_tensor_bookkeeping_proof.{0, 0}.1
    inp.rDeg inp.sDeg inp.dDim inp.nTwist inp.hs_le inp.hWeightZero
  have htSig_mem : inp.tSig ∈ inp.TBsig := by
    apply Proofs.Section5ActiveFlag.poincare_kunneth_weight_zero_tensor_bookkeeping_proof.2
      inp.TBsig inp.TBsig' inp.TdRsig inp.TdRsig' inp.cZsig
      inp.hSplitBsig inp.hSplitdRsig inp.hcZsig_inj inp.hcZsig_T inp.hcZsig_T' inp.tSig
    rw [inp.htSig_dR]
    exact inp.hσdR_T _ (inp.hcZ_T _ inp.ht_mem)
  refine ⟨hDeg.1, hDeg.2, ⟨inp.tSig, htSig_mem, inp.htSig_dR, inp.htSig_et2, ?_⟩⟩
  intro t' ht'
  exact inp.hcZsig_inj (ht'.trans inp.htSig_dR.symm)

theorem thm_1_3_hodge_loci_equivariance_and_descent_proof
    {X : Type} (inp : HodgeLociInput X) :
    (∀ σ : ℂ ≃ₐ[inp.k0] ℂ,
      Set.BijOn (inp.act σ)
        {W | IsMaxIrredComponent inp.IsIrredClosed inp.HL W}
        {W | IsMaxIrredComponent inp.IsIrredClosed inp.HL W}) ∧
    (∀ i : Fin inp.mCoeff, IsAlgebraic inp.k0 (inp.grobnerCoeff i)) ∧
    (Set.range (fun σ : ℂ ≃ₐ[inp.k0] ℂ => inp.act σ inp.W0)).Finite ∧
    (∀ z : ℂ, (∀ σ : ℂ ≃ₐ[inp.k0] ℂ, σ z = z) → z ∈ inp.k0) := by
  have hBij : ∀ σ : ℂ ≃ₐ[inp.k0] ℂ,
      Set.BijOn (inp.act σ)
        {W | IsMaxIrredComponent inp.IsIrredClosed inp.HL W}
        {W | IsMaxIrredComponent inp.IsIrredClosed inp.HL W} := by
    intro σ
    exact Proofs.Section5LociMT.hodge_locus_baire_maximality_bijection_proof
      inp.IsIrredClosed inp.IsIrredClosed inp.HL inp.HL
      (inp.act σ) (inp.act σ.symm)
      (fun W => by rw [← inp.hAct_mul, AlgEquiv.self_trans_symm, inp.hAct_id])
      (fun W => by rw [← inp.hAct_mul, AlgEquiv.symm_trans_self, inp.hAct_id])
      (inp.hAct_mono σ) (inp.hAct_mono σ.symm)
      (inp.hAct_irred σ) (inp.hAct_irred σ.symm)
      (inp.hAct_HL σ) (inp.hAct_HL σ.symm)
  have hOrbCount : (Set.range (fun σ : ℂ ≃ₐ[inp.k0] ℂ => inp.act σ inp.W0)).Countable := by
    apply inp.hCompCountable.mono
    rintro W ⟨σ, rfl⟩
    exact (hBij σ).mapsTo inp.hW0_max
  have hFin := Proofs.Section5LociMT.finite_orbit_and_char0_galois_descent_proof
    inp.k0 inp.act inp.hAct_id inp.hAct_mul inp.W0 hOrbCount inp.grobnerCoeff inp.hGrobner_stab
  exact ⟨hBij, hFin.1, hFin.2.1, hFin.2.2⟩

theorem thm_1_4_mumford_tate_conjugation_proof
    {GBC GBCsig GdR Gdsig GB2 GB2sig Get2 Gsiget2 : Type}
    {TBQ TBQsig TBC TBCsig TdR Tdsig TB2 TB2sig Tet2 Tsiget2 : Type}
    [Group GBC] [Group GBCsig] [Group GdR] [Group Gdsig]
    [Group GB2] [Group GB2sig] [Group Get2] [Group Gsiget2]
    [MulAction GBC TBC] [MulAction GBCsig TBCsig]
    [MulAction GdR TdR] [MulAction Gdsig Tdsig]
    [MulAction GB2 TB2] [MulAction GB2sig TB2sig]
    [MulAction Get2 Tet2] [MulAction Gsiget2 Tsiget2]
    (inp : MumfordTateInput
      GBC GBCsig GdR Gdsig GB2 GB2sig Get2 Gsiget2
      TBQ TBQsig TBC TBCsig TdR Tdsig TB2 TB2sig Tet2 Tsiget2) :
    let MT1_C : Subgroup GBC := tensorStabilizer (inp.ιC '' inp.S1)
    let MT2_C : Subgroup GBCsig := tensorStabilizer (inp.ιCsig '' inp.S2)
    let MT1_2 : Subgroup GB2 := tensorStabilizer (inp.ι2 '' inp.S1)
    let MT2_2 : Subgroup GB2sig := tensorStabilizer (inp.ι2sig '' inp.S2)
    let MT1dR : Subgroup GdR := MT1_C.map inp.cG.toMonoidHom
    let MT2dR : Subgroup Gdsig := MT2_C.map inp.cGsig.toMonoidHom
    let MT1et2 : Subgroup Get2 := MT1_2.map inp.compG.toMonoidHom
    let MT2et2 : Subgroup Gsiget2 := MT2_2.map inp.compGsig.toMonoidHom
    MT1dR.map inp.σGdR.toMonoidHom = MT2dR ∧
    MT1et2.map inp.σGet2.toMonoidHom = MT2et2 ∧
    Nonempty (MT1_C ≃* MT2_C) ∧
    Nonempty (MT1_2 ≃* MT2_2) ∧
    Nonempty (MT1et2 ≃* MT2et2) :=
  Proofs.Section5LociMT.mumford_tate_stabilizer_conjugation_proof
    inp.cG inp.cGsig inp.compG inp.compGsig inp.σGdR inp.σGet2
    inp.ιC inp.ιCsig inp.ι2 inp.ι2sig
    inp.cT inp.cTsig inp.compT inp.compTsig inp.σTdR inp.σTet2
    inp.hc_equiv inp.hcsig_equiv inp.hcomp_equiv inp.hcompsig_equiv
    inp.hσdR_equiv inp.hσet2_equiv
    inp.S1 inp.S2 inp.Φ inp.hΦ_bij inp.hΦ_dR inp.hΦ_et2

theorem prop_5_1_paired_flag_generation_proof
    {k : Type} [Field k] (inp : PairedFlagInput k) :
    ∀ r : ℤ, inp.jMin ≤ r → r ≤ inp.jMax + 1 →
      (⨆ i : Fin inp.n, (inp.P i).step r) = inp.F.step r :=
  (Proofs.AppendixPairedFlags.specialization_and_flag_forcing_reconstruction_proof.{0, 0, 0, 0}
    inp.F inp.jMin inp.jMax inp.hj_le inp.basis inp.jump inp.hAdapted
    inp.P inp.hP_le inp.hP_gt).1

end AbsoluteHodge.Proofs.Headlines
end
