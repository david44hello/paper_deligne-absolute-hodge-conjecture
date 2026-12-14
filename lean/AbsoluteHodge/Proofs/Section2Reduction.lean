/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AbsoluteHodge.Defs.Core

/-! # Sections 2 & 3 Proofs: Number-Field Reduction, Complex Conjugation & Wire Calculus -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Proofs.Section2Reduction

open Matrix Finset

theorem pullback_reduction_from_number_field_proof
    {VX VXsig VY1 VY2 VXdR VXsigdR VY1dR VY2dR VXet VXsiget VY1et VY2et : Type*}
    (jB : VY1 → VX) (jBsig : VY2 → VXsig)
    (jDR : VY1dR → VXdR) (jDRsig : VY2dR → VXsigdR)
    (jEt2 : VY1et → VXet) (jEt2sig : VY2et → VXsiget)
    (cX : VX → VXdR) (cXsig : VXsig → VXsigdR) (hcXsig_inj : Function.Injective cXsig)
    (cY1 : VY1 → VY1dR) (cY2 : VY2 → VY2dR)
    (compX : VX → VXet) (compXsig : VXsig → VXsiget)
    (compY1 : VY1 → VY1et) (compY2 : VY2 → VY2et)
    (σdR_X : VXdR → VXsigdR) (σdR_Y : VY1dR → VY2dR)
    (σet2_X : VXet → VXsiget) (σet2_Y : VY1et → VY2et)
    (hcomm_cX : ∀ y, cX (jB y) = jDR (cY1 y))
    (hcomm_cXsig : ∀ y, cXsig (jBsig y) = jDRsig (cY2 y))
    (hcomm_compX : ∀ y, compX (jB y) = jEt2 (compY1 y))
    (hcomm_compXsig : ∀ y, compXsig (jBsig y) = jEt2sig (compY2 y))
    (hcomm_σdR : ∀ y, jDRsig (σdR_Y y) = σdR_X (jDR y))
    (hcomm_σet2 : ∀ y, jEt2sig (σet2_Y y) = σet2_X (jEt2 y))
    (v : VX) (w0 : VY1) (hpull : jB w0 = v)
    (w0sig : VY2) (hdR : cY2 w0sig = σdR_Y (cY1 w0))
    (het2 : compY2 w0sig = σet2_Y (compY1 w0)) :
    ∃ vsig : VXsig,
      cXsig vsig = σdR_X (cX v) ∧
      compXsig vsig = σet2_X (compX v) ∧
      ∀ v' : VXsig, cXsig v' = σdR_X (cX v) → v' = vsig := by
  refine ⟨jBsig w0sig, ?_, ?_, ?_⟩
  · calc cXsig (jBsig w0sig)
        = jDRsig (cY2 w0sig) := hcomm_cXsig w0sig
      _ = jDRsig (σdR_Y (cY1 w0)) := by rw [hdR]
      _ = σdR_X (jDR (cY1 w0)) := hcomm_σdR (cY1 w0)
      _ = σdR_X (cX (jB w0)) := by rw [← hcomm_cX w0]
      _ = σdR_X (cX v) := by rw [hpull]
  · calc compXsig (jBsig w0sig)
        = jEt2sig (compY2 w0sig) := hcomm_compXsig w0sig
      _ = jEt2sig (σet2_Y (compY1 w0)) := by rw [het2]
      _ = σet2_X (jEt2 (compY1 w0)) := hcomm_σet2 (compY1 w0)
      _ = σet2_X (compX (jB w0)) := by rw [← hcomm_compX w0]
      _ = σet2_X (compX v) := by rw [hpull]
  · intro v' hv'
    apply hcXsig_inj
    rw [hv', hcomm_cXsig, hdR, hcomm_σdR, ← hcomm_cX, hpull]

theorem complex_conjugation_tate_twist_and_K0_reduction_proof :
    (∀ (p : ℕ) (x : ℝ),
      starRingEnd ℂ (((2 * (Real.pi : ℂ) * Complex.I) ^ p) * (x : ℂ)) =
        ((-1 : ℂ) ^ p) * ((2 * (Real.pi : ℂ) * Complex.I) ^ p) * (x : ℂ)) ∧
    (∀ n : ℕ,
      starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℂ) ^ n))) =
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℂ) ^ n)))⁻¹) ∧
    (∀ {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (p : ℕ)
      (f : MultilinearMap R (fun _ : Fin p => M) N) (v : Fin p → M),
      f (fun i => (-1 : R) • v i) = ((-1 : R) ^ p) • f v) ∧
    (∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∨
      (σ.trans complexConjEquiv) Complex.I = Complex.I) ∧
    (∀ P : (ℂ ≃+* ℂ) → Prop,
      P complexConjEquiv →
      (∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I → P σ) →
      (∀ σ τ : ℂ ≃+* ℂ, P σ → P τ → P (σ.trans τ)) →
      ∀ σ : ℂ ≃+* ℂ, P σ) := by
  have hAut : ∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∨
      (σ.trans complexConjEquiv) Complex.I = Complex.I := by
    intro σ
    have hsq : (σ Complex.I) ^ 2 = Complex.I ^ 2 := by
      calc (σ Complex.I) ^ 2 = σ (Complex.I ^ 2) := (map_pow σ Complex.I 2).symm
        _ = σ (-1) := by rw [Complex.I_sq]
        _ = -1 := by simp
        _ = Complex.I ^ 2 := Complex.I_sq.symm
    have hfac : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      exact sub_eq_zero.mp h1
    · right
      have hneg : σ Complex.I = -Complex.I := eq_neg_of_add_eq_zero_left h2
      change starRingEnd ℂ (σ Complex.I) = Complex.I
      rw [hneg, map_neg, Complex.conj_I, neg_neg]
  refine ⟨?_, ?_, ?_, hAut, ?_⟩
  · intro p x
    rw [map_mul, map_pow, Complex.conj_ofReal]
    have hbase : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I) =
        (-1 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hbase, mul_pow]
  · intro n
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    rw [map_div₀, map_mul, map_mul, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  · intro R M N _ _ _ _ _ p f v
    rw [f.map_smul_univ (fun _ : Fin p => (-1 : R)) v]
    simp [Finset.prod_const]
  · intro P hConj hFix hTrans σ
    rcases hAut σ with h1 | h2
    · exact hFix σ h1
    · have hτ : P (σ.trans complexConjEquiv) := hFix _ h2
      have hcomp : P ((σ.trans complexConjEquiv).trans complexConjEquiv) := hTrans _ _ hτ hConj
      have heq : (σ.trans complexConjEquiv).trans complexConjEquiv = σ := by
        ext z
        change starRingEnd ℂ (starRingEnd ℂ (σ z)) = σ z
        exact star_involutive (σ z)
      rwa [heq] at hcomp

private lemma arrow_test_of_strictMono {L : Type*} [SemilatticeSup L] (size : L → ℝ)
    (hMono : StrictMono size) (a b : L) :
    size (a ⊔ b) = size b ↔ a ≤ b := by
  constructor
  · intro h
    have hle : b ≤ a ⊔ b := le_sup_right
    have heq : a ⊔ b = b := by
      by_contra hne
      have hlt : b < a ⊔ b := lt_of_le_of_ne hle (Ne.symm hne)
      exact ne_of_gt (hMono hlt) h
    exact sup_eq_right.mp heq
  · intro h
    rw [sup_eq_right.mpr h]

theorem wire_size_and_arrow_test_calculus_proof :
    (∀ {L : Type*} [SemilatticeSup L] (size : L → ℝ),
      StrictMono size → ∀ a b : L, size (a ⊔ b) = size b ↔ a ≤ b) ∧
    (∀ {L₁ L₂ : Type*} [SemilatticeSup L₁] [SemilatticeSup L₂]
      (size₁ : L₁ → ℝ) (size₂ : L₂ → ℝ),
      StrictMono size₁ → StrictMono size₂ →
      ∀ (a₁ b₁ : L₁) (a₂ b₂ : L₂),
        size₁ (a₁ ⊔ b₁) = size₂ (a₂ ⊔ b₂) → size₁ b₁ = size₂ b₂ →
        (a₁ ≤ b₁ ↔ a₂ ≤ b₂)) ∧
    (∀ B : ℝ, 0 < B →
      wireFlagSize (4 * B) 1 0 1 0 0 = 8 * B ∧
      unitWireHotSize (-B) (4 * B) = 10 * B ∧
      wireFlagSize (4 * B) 1 0 1 0 0 < unitWireHotSize (-B) (4 * B)) := by
  refine ⟨fun size hMono a b => arrow_test_of_strictMono size hMono a b, ?_, ?_⟩
  · intro L₁ L₂ _ _ size₁ size₂ hMono₁ hMono₂ a₁ b₁ a₂ b₂ hSup hB
    rw [← arrow_test_of_strictMono size₁ hMono₁, ← arrow_test_of_strictMono size₂ hMono₂, hSup, hB]
  · intro B hB
    unfold wireFlagSize unitWireHotSize
    refine ⟨by ring, by ring, by linarith⟩

theorem seed_intersection_det_and_height_budget_proof :
    (∀ a D : ℤ, 2 ≤ D →
      (seedIntersectionMatrix a D).det = -D ^ 2 ∧ (seedIntersectionMatrix a D).det ≠ 0) ∧
    (∀ dF dExt : ℕ, 0 < dF → 0 < dExt →
      ((dExt : ℝ) / ((dF * dExt : ℕ) : ℝ)) = (1 : ℝ) / (dF : ℝ)) ∧
    (∀ C0 δ : ℝ, 0 ≤ C0 → 0 < δ →
      ∃ κ0 : ℝ, 1 ≤ κ0 ∧ ∀ κ : ℝ, κ0 ≤ κ →
        1 + Real.log κ + C0 * (1 + Real.log κ) ≤ δ * κ ^ ((1 : ℝ) / 3)) ∧
    (max (1 / 2 : ℝ) (max (7 / 10 : ℝ) ((1 + 1 / 3 : ℝ) / 2)) = 7 / 10 ∧
      (7 / 10 : ℝ) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a D hD
    have hdet : (seedIntersectionMatrix a D).det = -D ^ 2 := by
      simp [seedIntersectionMatrix, Matrix.det_fin_two, sq]
    refine ⟨hdet, ?_⟩
    rw [hdet]
    nlinarith
  · intro dF dExt hdF hdExt
    have h1 : (dF : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdF)
    have h2 : (dExt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdExt)
    push_cast
    field_simp
  · intro C0 δ hC0 hδ
    set M : ℝ := max 1 (7 * (1 + C0) / δ)
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : 7 * (1 + C0) / δ ≤ M := le_max_right _ _
    refine ⟨M ^ (6 : ℕ), one_le_pow₀ hM1, ?_⟩
    intro κ hκ
    have hκ1 : 1 ≤ κ := le_trans (one_le_pow₀ hM1) hκ
    have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
    set u : ℝ := κ ^ ((1 : ℝ) / 6)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hκ0 _
    have hu_ge_M : M ≤ u := by
      have hpow : (M ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) ≤ κ ^ ((1 : ℝ) / 6) :=
        Real.rpow_le_rpow (pow_nonneg (le_trans zero_le_one hM1) 6) hκ (by norm_num)
      have hsimp : (M ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) = M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans zero_le_one hM1)]
        norm_num
      rwa [hsimp] at hpow
    have hu1 : 1 ≤ u := le_trans hM1 hu_ge_M
    have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
    have hlog_eq : Real.log u = (1 / 6 : ℝ) * Real.log κ := by
      simp only [u, Real.log_rpow hκ0]
    have hlog_κ : 1 + Real.log κ ≤ 7 * u := by
      linarith
    have hu_sq : u * u = κ ^ ((1 : ℝ) / 3) := by
      simp only [u]
      rw [← Real.rpow_add hκ0]
      norm_num
    have hδu : 7 * (1 + C0) ≤ δ * u := by
      have hmul := mul_le_mul_of_nonneg_left (le_trans hM2 hu_ge_M) (le_of_lt hδ)
      rwa [mul_div_cancel₀ _ (ne_of_gt hδ)] at hmul
    calc 1 + Real.log κ + C0 * (1 + Real.log κ)
        = (1 + C0) * (1 + Real.log κ) := by ring
      _ ≤ (1 + C0) * (7 * u) := mul_le_mul_of_nonneg_left hlog_κ (by linarith)
      _ = (7 * (1 + C0)) * u := by ring
      _ ≤ (δ * u) * u := mul_le_mul_of_nonneg_right hδu (le_of_lt hu_pos)
      _ = δ * (u * u) := by ring
      _ = δ * κ ^ ((1 : ℝ) / 3) := by rw [hu_sq]
  · norm_num

end AbsoluteHodge.Proofs.Section2Reduction
end
