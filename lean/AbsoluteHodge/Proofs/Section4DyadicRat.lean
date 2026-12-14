/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AbsoluteHodge.Defs.Core

/-! # Section 4 Proofs: Hodge--Riemann Gram Rationality, Shear Isomorphism & `ℤ_[2]` Diophantine Engine -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Proofs.Section4DyadicRat

open Matrix Finset

private lemma int_pow_two_dvd_of_padicInt_dvd (k : ℕ) (z : ℤ)
    (hdvd : (2 : ℤ_[2]) ^ k ∣ (z : ℤ_[2])) :
    (2 : ℤ) ^ k ∣ z := by
  have hmem : (z : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ k} := by
    simpa [Ideal.mem_span_singleton] using hdvd
  have hnorm : ‖(z : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(k : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (z : ℤ_[2]) k).mpr hmem
  rw [PadicInt.norm_def, PadicInt.coe_intCast] at hnorm
  simpa using (Padic.norm_int_le_pow_iff_dvd (p := 2) z k).mp hnorm

private lemma padicInt_isUnit_of_odd (u : ℕ) (hodd : Odd u) :
    IsUnit (u : ℤ_[2]) := by
  have hu_ne_nat : u ≠ 0 := by rcases hodd with ⟨m, rfl⟩; omega
  have hu_ne : (u : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hu_ne_nat
  have hspec := PadicInt.unitCoeff_spec hu_ne
  cases hv : (u : ℤ_[2]).valuation with
  | zero =>
    rw [hv, pow_zero, mul_one] at hspec
    rw [hspec]
    exact Units.isUnit _
  | succ k =>
    have h2dvd : (2 : ℤ_[2]) ^ 1 ∣ (u : ℤ_[2]) := by
      refine ⟨(PadicInt.unitCoeff hu_ne : ℤ_[2]) * (2 : ℤ_[2]) ^ k, ?_⟩
      calc (u : ℤ_[2])
          = (PadicInt.unitCoeff hu_ne : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ (u : ℤ_[2]).valuation := hspec
        _ = (PadicInt.unitCoeff hu_ne : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ (k + 1) := by rw [hv]
        _ = (2 : ℤ_[2]) ^ 1 * ((PadicInt.unitCoeff hu_ne : ℤ_[2]) * (2 : ℤ_[2]) ^ k) := by
            rw [pow_succ]; push_cast; ring
    have h2z : (2 : ℤ) ^ 1 ∣ (u : ℤ) :=
      int_pow_two_dvd_of_padicInt_dvd 1 (u : ℤ) (by simpa using h2dvd)
    have h2n : 2 ∣ u := Int.ofNat_dvd.mp (by simpa using h2z)
    rcases hodd with ⟨m, rfl⟩
    omega

private lemma pow_two_le_abs_of_dvd {k : ℕ} {Δ : ℤ} (hne : Δ ≠ 0)
    (hdvd : (2 : ℤ) ^ k ∣ Δ) :
    ((2 : ℝ) ^ k) ≤ (|Δ| : ℝ) := by
  have hdvdNat : 2 ^ k ∣ Δ.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_pow] using h
  have hleNat : 2 ^ k ≤ Δ.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvdNat
  have hleR : ((2 ^ k : ℕ) : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast hleNat
  have habs : (Δ.natAbs : ℝ) = (|Δ| : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  simpa [Nat.cast_pow, habs] using hleR

theorem hodge_riemann_gram_rationality_criterion_proof
    {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (hG : (G.map (algebraMap ℤ ℚ)).det ≠ 0)
    (w : Fin m → ℚ_[2])
    (hFunc : ∀ r : Fin m,
      IsRationalPadic (∑ s : Fin m, (algebraMap ℤ ℚ_[2] (G r s)) * w s)) :
    IsRationalPadicVec w := by
  choose q hq using hFunc
  set Gℚ : Matrix (Fin m) (Fin m) ℚ := G.map (algebraMap ℤ ℚ)
  have hGinv : Gℚ⁻¹ * Gℚ = 1 := Matrix.nonsing_inv_mul Gℚ (isUnit_iff_ne_zero.mpr hG)
  set f : ℚ →+* ℚ_[2] := algebraMap ℚ ℚ_[2]
  have hGinv2 : Gℚ⁻¹.map f * Gℚ.map f = 1 := by
    rw [← Matrix.map_mul, hGinv]
    exact Matrix.map_one f (map_zero f) (map_one f)
  have hmulVec : (Gℚ.map f) *ᵥ w = fun r => f (q r) := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Gℚ, f]
    rw [hq r]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [map_intCast]
  have hw_eq : w = (Gℚ⁻¹.map f) *ᵥ (fun r => f (q r)) := by
    calc w = (1 : Matrix (Fin m) (Fin m) ℚ_[2]) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (Gℚ⁻¹.map f * Gℚ.map f) *ᵥ w := by rw [hGinv2]
      _ = (Gℚ⁻¹.map f) *ᵥ ((Gℚ.map f) *ᵥ w) := (Matrix.mulVec_mulVec w (Gℚ⁻¹.map f) (Gℚ.map f)).symm
      _ = (Gℚ⁻¹.map f) *ᵥ (fun r => f (q r)) := by rw [hmulVec]
  intro i
  refine ⟨(Gℚ⁻¹ *ᵥ q) i, ?_⟩
  have hi := congrFun hw_eq i
  rw [hi]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, f]

theorem shear_matrix_graph_isomorphism_proof
    {R : Type*} [CommRing R] (α : R) :
    (shearMatrix α * shearMatrixInv α = 1 ∧ shearMatrixInv α * shearMatrix α = 1) ∧
    (∀ x y : R, (x, y) ∈ graphSubmodule R α ↔
      (shearMatrixInv α *ᵥ ![x, y]) 1 = 0) ∧
    (Nonempty (((R × R) ⧸ graphSubmodule R α) ≃ₗ[R] R)) ∧
    (∀ ξ₁ ξ₂ : R,
      (∀ x : R, ξ₁ * x + ξ₂ * (α * x) = 0) ↔ ξ₁ + α * ξ₂ = 0) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, shearMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, shearMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x y
    simp [graphSubmodule, shearMatrixInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    constructor
    · intro h; rw [h]; ring
    · intro h; linear_combination h
  · let φ : (R × R) →ₗ[R] R :=
      { toFun := fun p => p.2 - α * p.1
        map_add' := fun a b => by dsimp; ring
        map_smul' := fun c a => by dsimp; ring }
    have hker : LinearMap.ker φ = graphSubmodule R α := by
      ext ⟨x, y⟩
      change y - α * x = 0 ↔ y = α * x
      exact sub_eq_zero
    have hsurj : Function.Surjective φ := by
      intro y
      refine ⟨(0, y), ?_⟩
      change y - α * 0 = y
      ring
    exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)⟩
  · intro ξ₁ ξ₂
    constructor
    · intro h
      have h1 := h 1
      linear_combination h1
    · intro h x
      linear_combination x * h

theorem short_graph_marker_threshold_arithmetic_proof :
    (∀ B : ℝ, (0 : ℝ) - (-B) + B / 2 = 3 * B / 2) ∧
    (∀ B n : ℕ, 1 ≤ B → 2 ≤ n →
      (3 * B * n : ℝ) + 3 * (B : ℝ) / 2 + 1 < (5 * B * n : ℝ)) ∧
    (∀ B n : ℕ, 1 ≤ B → 2 ≤ n → ∀ a1 b1 a2 b2 : ℤ,
      (|a1| : ℝ) < (2 : ℝ) ^ ((3 * B * n : ℝ) / 2) →
      (|b1| : ℝ) < (2 : ℝ) ^ ((3 * B * n : ℝ) / 2) →
      (|a2| : ℝ) < (2 : ℝ) ^ ((3 * B * (n + 1) : ℝ) / 2) →
      (|b2| : ℝ) < (2 : ℝ) ^ ((3 * B * (n + 1) : ℝ) / 2) →
      ((2 : ℤ) ^ (5 * B * n) ∣ a1 * b2 - a2 * b1) →
      a1 * b2 - a2 * b1 = 0) := by
  have hGap : ∀ B n : ℕ, 1 ≤ B → 2 ≤ n →
      (3 * B * n : ℝ) + 3 * (B : ℝ) / 2 + 1 < (5 * B * n : ℝ) := by
    intro B n hB hn
    have hB' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  refine ⟨fun B => by ring, hGap, ?_⟩
  intro B n hB hn a1 b1 a2 b2 ha1 hb1 ha2 hb2 hdvd
  set Δ : ℤ := a1 * b2 - a2 * b1
  set E1 : ℝ := (3 * B * n : ℝ) / 2
  set E2 : ℝ := (3 * B * (n + 1) : ℝ) / 2
  have hprod1 : (|a1| : ℝ) * (|b2| : ℝ) < (2 : ℝ) ^ E1 * (2 : ℝ) ^ E2 :=
    mul_lt_mul'' ha1 hb2 (abs_nonneg _) (abs_nonneg _)
  have hprod2 : (|a2| : ℝ) * (|b1| : ℝ) < (2 : ℝ) ^ E2 * (2 : ℝ) ^ E1 :=
    mul_lt_mul'' ha2 hb1 (abs_nonneg _) (abs_nonneg _)
  have hsum_exp : E1 + E2 + 1 = (3 * B * n : ℝ) + 3 * (B : ℝ) / 2 + 1 := by
    simp only [E1, E2]; ring
  have hΔ_lt : (|Δ| : ℝ) < (2 : ℝ) ^ (5 * B * n : ℕ) := by
    have htri : (|Δ| : ℝ) ≤ (|a1| : ℝ) * (|b2| : ℝ) + (|a2| : ℝ) * (|b1| : ℝ) := by
      have h1 : (|a1 * b2 - a2 * b1| : ℝ) ≤ |(a1 : ℝ) * (b2 : ℝ)| + |(a2 : ℝ) * (b1 : ℝ)| := by
        simpa [Int.cast_abs, Int.cast_sub, Int.cast_mul] using
          abs_sub ((a1 : ℝ) * (b2 : ℝ)) ((a2 : ℝ) * (b1 : ℝ))
      simpa [Δ, abs_mul, Int.cast_abs] using h1
    have h2 : (|a1| : ℝ) * (|b2| : ℝ) + (|a2| : ℝ) * (|b1| : ℝ) <
        (2 : ℝ) ^ ((3 * B * n : ℝ) + 3 * (B : ℝ) / 2 + 1) := by
      have hadd := add_lt_add hprod1 hprod2
      have hrhs : (2 : ℝ) ^ E1 * (2 : ℝ) ^ E2 + (2 : ℝ) ^ E2 * (2 : ℝ) ^ E1 =
          (2 : ℝ) ^ ((3 * B * n : ℝ) + 3 * (B : ℝ) / 2 + 1) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hc : E2 + E1 = E1 + E2 := add_comm E2 E1
        rw [hc, ← two_mul, ← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2)]
        · congr 1; linarith [hsum_exp]
        · positivity
      linarith
    have h3 : (2 : ℝ) ^ ((3 * B * n : ℝ) + 3 * (B : ℝ) / 2 + 1) < (2 : ℝ) ^ (5 * B * n : ℕ) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      simpa [Nat.cast_mul] using hGap B n hB hn
    linarith
  by_contra hne
  have hgeR : (2 : ℝ) ^ (5 * B * n) ≤ (|Δ| : ℝ) := pow_two_le_abs_of_dvd hne hdvd
  linarith

theorem dyadic_consecutive_determinant_rationality_proof
    (α : ℤ_[2]) (B n0 : ℕ) (hB : 1 ≤ B)
    (hApprox : ∀ n : ℕ, n0 ≤ n →
      ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
        (|a| : ℝ) < (2 : ℝ) ^ ((3 * B * n : ℝ) / 2) ∧
        (|b| : ℝ) < (2 : ℝ) ^ ((3 * B * n : ℝ) / 2) ∧
        ((2 : ℤ_[2]) ^ (5 * B * n) ∣ (a : ℤ_[2]) + (b : ℤ_[2]) * α)) :
    IsRationalPadic (α : ℚ_[2]) := by
  set N : ℕ := max n0 2
  have hN0 : n0 ≤ N := le_max_left _ _
  have hN2 : 2 ≤ N := le_max_right _ _
  have hEx : ∀ k : ℕ, ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
      (|a| : ℝ) < (2 : ℝ) ^ ((3 * (B : ℝ) * ((N + k : ℕ) : ℝ)) / 2) ∧
      (|b| : ℝ) < (2 : ℝ) ^ ((3 * (B : ℝ) * ((N + k : ℕ) : ℝ)) / 2) ∧
      ((2 : ℤ_[2]) ^ (5 * B * (N + k)) ∣ (a : ℤ_[2]) + (b : ℤ_[2]) * α) := fun k =>
    hApprox (N + k) (le_trans hN0 (Nat.le_add_right N k))
  choose a b hne ha hb hdvd using hEx
  have hConsec : ∀ k : ℕ, a k * b (k + 1) - a (k + 1) * b k = 0 := by
    intro k
    have hd1 : (2 : ℤ_[2]) ^ (5 * B * (N + k)) ∣ (a k : ℤ_[2]) + (b k : ℤ_[2]) * α := hdvd k
    have hd2 : (2 : ℤ_[2]) ^ (5 * B * (N + k)) ∣ (a (k + 1) : ℤ_[2]) + (b (k + 1) : ℤ_[2]) * α := by
      apply dvd_trans _ (hdvd (k + 1))
      exact pow_dvd_pow (2 : ℤ_[2]) (Nat.mul_le_mul_left (5 * B) (Nat.add_le_add_left (Nat.le_succ k) N))
    have hdet_dvd_padic :
        (2 : ℤ_[2]) ^ (5 * B * (N + k)) ∣ ((a k * b (k + 1) - a (k + 1) * b k : ℤ) : ℤ_[2]) := by
      have hcomb :
          ((a k * b (k + 1) - a (k + 1) * b k : ℤ) : ℤ_[2]) =
            (b (k + 1) : ℤ_[2]) * ((a k : ℤ_[2]) + (b k : ℤ_[2]) * α) -
            (b k : ℤ_[2]) * ((a (k + 1) : ℤ_[2]) + (b (k + 1) : ℤ_[2]) * α) := by
        push_cast; ring
      rw [hcomb]
      exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    have hdet_dvd : (2 : ℤ) ^ (5 * B * (N + k)) ∣ a k * b (k + 1) - a (k + 1) * b k :=
      int_pow_two_dvd_of_padicInt_dvd _ _ hdet_dvd_padic
    have hcast_succ : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by
      push_cast; ring
    have ha2 : (|a (k + 1)| : ℝ) < (2 : ℝ) ^ ((3 * (B : ℝ) * (((N + k : ℕ) : ℝ) + 1)) / 2) := by
      rw [← hcast_succ]; exact ha (k + 1)
    have hb2 : (|b (k + 1)| : ℝ) < (2 : ℝ) ^ ((3 * (B : ℝ) * (((N + k : ℕ) : ℝ) + 1)) / 2) := by
      rw [← hcast_succ]; exact hb (k + 1)
    exact short_graph_marker_threshold_arithmetic_proof.2.2 B (N + k) hB (by omega)
      (a k) (b k) (a (k + 1)) (b (k + 1)) (ha k) (hb k) ha2 hb2 hdet_dvd
  have hProp : ∀ k : ℕ, a 0 * b k = a k * b 0 := by
    intro k
    induction k with
    | zero => ring
    | succ k ih =>
      have hc : a k * b (k + 1) = a (k + 1) * b k := sub_eq_zero.mp (hConsec k)
      rcases hne k with hak | hbk
      · have hmul : a k * (a 0 * b (k + 1)) = a k * (a (k + 1) * b 0) := by
          calc a k * (a 0 * b (k + 1))
              = a 0 * (a k * b (k + 1)) := by ring
            _ = a 0 * (a (k + 1) * b k) := by rw [hc]
            _ = a (k + 1) * (a 0 * b k) := by ring
            _ = a (k + 1) * (a k * b 0) := by rw [ih]
            _ = a k * (a (k + 1) * b 0) := by ring
        exact mul_left_cancel₀ hak hmul
      · have hmul : b k * (a 0 * b (k + 1)) = b k * (a (k + 1) * b 0) := by
          calc b k * (a 0 * b (k + 1))
              = (a 0 * b k) * b (k + 1) := by ring
            _ = (a k * b 0) * b (k + 1) := by rw [ih]
            _ = b 0 * (a k * b (k + 1)) := by ring
            _ = b 0 * (a (k + 1) * b k) := by rw [hc]
            _ = b k * (a (k + 1) * b 0) := by ring
        exact mul_left_cancel₀ hbk hmul
  have hb0_ne : b 0 ≠ 0 := by
    intro hb0
    have ha0_ne : a 0 ≠ 0 := (hne 0).resolve_right (not_not.mpr hb0)
    have hd0 : (2 : ℤ_[2]) ^ (5 * B * N) ∣ (a 0 : ℤ_[2]) := by
      have h := hdvd 0
      simpa [hb0] using h
    have hd0z : (2 : ℤ) ^ (5 * B * N) ∣ a 0 := int_pow_two_dvd_of_padicInt_dvd _ _ hd0
    have hleR : (2 : ℝ) ^ (5 * B * N) ≤ (|a 0| : ℝ) := pow_two_le_abs_of_dvd ha0_ne hd0z
    have hltR : (|a 0| : ℝ) < (2 : ℝ) ^ (5 * B * N : ℕ) := by
      refine lt_trans (by simpa using ha 0) ?_
      rw [← Real.rpow_natCast]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      have hB' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      push_cast; nlinarith
    linarith
  have hbk_ne : ∀ k : ℕ, b k ≠ 0 := by
    intro k hbk
    have hak0 : a k = 0 := by
      have h := hProp k
      rw [hbk, mul_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hb0_ne
    exact (hne k).elim (fun h => h hak0) (fun h => h hbk)
  set z : ℤ_[2] := (a 0 : ℤ_[2]) + (b 0 : ℤ_[2]) * α
  have hz_dvd : ∀ k : ℕ, (2 : ℤ_[2]) ^ (3 * B * (N + k)) ∣ z := by
    intro k
    have hprod_eq : (b k : ℤ_[2]) * z = (b 0 : ℤ_[2]) * ((a k : ℤ_[2]) + (b k : ℤ_[2]) * α) := by
      have hp : ((a 0 * b k : ℤ) : ℤ_[2]) = ((a k * b 0 : ℤ) : ℤ_[2]) := by
        exact_mod_cast hProp k
      push_cast at hp
      simp only [z]
      linear_combination hp
    have hd_prod : (2 : ℤ_[2]) ^ (5 * B * (N + k)) ∣ (b k : ℤ_[2]) * z := by
      rw [hprod_eq]
      exact dvd_mul_of_dvd_right (hdvd k) _
    set mNat : ℕ := (b k).natAbs
    have hm_pos : 0 < mNat := Int.natAbs_pos.mpr (hbk_ne k)
    set v : ℕ := mNat.factorization 2
    set u : ℕ := mNat / 2 ^ v
    have h2v_dvd : 2 ^ v ∣ mNat := Nat.ordProj_dvd mNat 2
    have hmu : 2 ^ v * u = mNat := Nat.mul_div_cancel' h2v_dvd
    have hu_odd : Odd u := by
      have hnot2 : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hm_pos)
      exact Nat.odd_iff.mpr (by omega)
    have hv_lt : v < 2 * B * (N + k) := by
      have h2v_le : (2 : ℝ) ^ v ≤ (|b k| : ℝ) := by
        have h1 : 2 ^ v ≤ mNat := Nat.le_of_dvd hm_pos h2v_dvd
        have h2 : ((2 ^ v : ℕ) : ℝ) ≤ (mNat : ℝ) := by exact_mod_cast h1
        have h3 : (mNat : ℝ) = (|b k| : ℝ) := by
          simp only [mNat]
          rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
        simpa [Nat.cast_pow] using h2.trans_eq h3
      have hlt : (|b k| : ℝ) < (2 : ℝ) ^ (2 * B * (N + k) : ℕ) := by
        refine lt_trans (hb k) ?_
        rw [← Real.rpow_natCast]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        have hB' : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        have hNk' : (2 : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + k by omega)
        have hprod : (2 : ℝ) ≤ (B : ℝ) * ((N + k : ℕ) : ℝ) := by nlinarith
        have hcast : ((2 * B * (N + k) : ℕ) : ℝ) = 2 * ((B : ℝ) * ((N + k : ℕ) : ℝ)) := by
          push_cast; ring
        rw [hcast]
        linarith
      have hpow_lt : (2 : ℝ) ^ v < (2 : ℝ) ^ (2 * B * (N + k)) := lt_of_le_of_lt h2v_le hlt
      by_contra hge
      push Not at hge
      have hpow_ge : (2 : ℝ) ^ (2 * B * (N + k)) ≤ (2 : ℝ) ^ v :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hge
      linarith
    have h5_split : 5 * B * (N + k) = 2 * B * (N + k) + 3 * B * (N + k) := by ring
    have hv_le5 : v ≤ 5 * B * (N + k) := by omega
    have h3_le_sub : 3 * B * (N + k) ≤ 5 * B * (N + k) - v := by omega
    have hbk_eq : (b k : ℤ_[2]) = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) ∨
        (b k : ℤ_[2]) = -((2 : ℤ_[2]) ^ v * (u : ℤ_[2])) := by
      rcases Int.natAbs_eq (b k) with hpos | hneg
      · left
        have h1 : (b k : ℤ) = ((2 ^ v * u : ℕ) : ℤ) := by rw [hmu]; exact hpos
        have h2 := congrArg (Int.cast (R := ℤ_[2])) h1
        simpa [Nat.cast_mul, Nat.cast_pow] using h2
      · right
        have h1 : (b k : ℤ) = -((2 ^ v * u : ℕ) : ℤ) := by rw [hmu]; exact hneg
        have h2 := congrArg (Int.cast (R := ℤ_[2])) h1
        simpa [Nat.cast_mul, Nat.cast_pow] using h2
    have hpow_split : (2 : ℤ_[2]) ^ (5 * B * (N + k)) =
        (2 : ℤ_[2]) ^ v * (2 : ℤ_[2]) ^ (5 * B * (N + k) - v) := by
      rw [← pow_add, Nat.add_sub_of_le hv_le5]
    have h2_ne : (2 : ℤ_[2]) ^ v ≠ 0 := pow_ne_zero v (by norm_num)
    have hunit_u : IsUnit (u : ℤ_[2]) := padicInt_isUnit_of_odd u hu_odd
    have hd_sub : (2 : ℤ_[2]) ^ (5 * B * (N + k) - v) ∣ z := by
      have hd_uz : (2 : ℤ_[2]) ^ (5 * B * (N + k) - v) ∣ (u : ℤ_[2]) * z := by
        rcases hbk_eq with hpos | hneg
        · rw [hpow_split, hpos] at hd_prod
          rcases hd_prod with ⟨c, hc⟩
          refine ⟨c, ?_⟩
          apply mul_left_cancel₀ h2_ne
          calc (2 : ℤ_[2]) ^ v * ((u : ℤ_[2]) * z)
              = (2 : ℤ_[2]) ^ v * (u : ℤ_[2]) * z := (mul_assoc _ _ _).symm
            _ = (2 : ℤ_[2]) ^ v * (2 : ℤ_[2]) ^ (5 * B * (N + k) - v) * c := hc
            _ = (2 : ℤ_[2]) ^ v * ((2 : ℤ_[2]) ^ (5 * B * (N + k) - v) * c) := mul_assoc _ _ _
        · rw [hpow_split, hneg] at hd_prod
          rcases hd_prod with ⟨c, hc⟩
          refine ⟨-c, ?_⟩
          apply mul_left_cancel₀ h2_ne
          calc (2 : ℤ_[2]) ^ v * ((u : ℤ_[2]) * z)
              = -(-((2 : ℤ_[2]) ^ v * (u : ℤ_[2])) * z) := by ring
            _ = -((2 : ℤ_[2]) ^ v * (2 : ℤ_[2]) ^ (5 * B * (N + k) - v) * c) := by rw [hc]
            _ = (2 : ℤ_[2]) ^ v * ((2 : ℤ_[2]) ^ (5 * B * (N + k) - v) * (-c)) := by ring
      rcases hunit_u with ⟨uUnit, huUnit⟩
      rcases hd_uz with ⟨c, hc⟩
      refine ⟨((uUnit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * c, ?_⟩
      calc z = ((uUnit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * ((uUnit : ℤ_[2]) * z) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = ((uUnit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * ((u : ℤ_[2]) * z) := by rw [huUnit]
        _ = ((uUnit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * ((2 : ℤ_[2]) ^ (5 * B * (N + k) - v) * c) := by rw [hc]
        _ = (2 : ℤ_[2]) ^ (5 * B * (N + k) - v) * (((uUnit⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * c) := by ring
    exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) h3_le_sub) hd_sub
  have hz_zero : z = 0 := by
    by_contra hne_z
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hne_z
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ‖z‖)
    have hnorm_le : ‖z‖ ≤ ((2 : ℕ) : ℝ) ^ (-(3 * B * (N + k) : ℤ)) := by
      have hmem : z ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (3 * B * (N + k))} := by
        simpa [Ideal.mem_span_singleton] using hz_dvd k
      exact (PadicInt.norm_le_pow_iff_mem_span_pow z (3 * B * (N + k))).mpr hmem
    have hinv : ((2 : ℕ) : ℝ) ^ (-(3 * B * (N + k) : ℤ)) = 1 / ((2 : ℝ) ^ (3 * B * (N + k))) := by
      rw [zpow_neg, one_div]
      norm_cast
    rw [hinv] at hnorm_le
    have hpow_ge : (k : ℝ) < (2 : ℝ) ^ (3 * B * (N + k)) := by
      have hk_le : k < 2 ^ (3 * B * (N + k)) := by
        calc k < 2 ^ k := Nat.lt_two_pow_self
          _ ≤ 2 ^ (3 * B * (N + k)) := Nat.pow_le_pow_right (by norm_num) (by
              have h1 : 1 * (N + k) ≤ 3 * B * (N + k) := Nat.mul_le_mul_right _ (by omega)
              omega)
      exact_mod_cast hk_le
    have hlt_inv : 1 / ((2 : ℝ) ^ (3 * B * (N + k))) < ‖z‖ := by
      have h1 : 1 / ‖z‖ < (2 : ℝ) ^ (3 * B * (N + k)) := lt_trans hk hpow_ge
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (3 * B * (N + k)) := by positivity
      rw [div_lt_iff₀ hpos2]
      have h2 := (div_lt_iff₀ hpos).mp h1
      linarith
    linarith
  refine ⟨-(a 0 : ℚ) / (b 0 : ℚ), ?_⟩
  have hcast : ((z : ℤ_[2]) : ℚ_[2]) = 0 := by rw [hz_zero]; simp
  simp only [z, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_intCast] at hcast
  have hb0_q2 : ((b 0 : ℤ) : ℚ_[2]) ≠ 0 := by exact_mod_cast hb0_ne
  have hα : (α : ℚ_[2]) = -((a 0 : ℤ) : ℚ_[2]) / ((b 0 : ℤ) : ℚ_[2]) := by
    apply eq_div_of_mul_eq hb0_q2
    linear_combination hcast
  rw [hα]
  simp [map_div₀, map_neg, map_intCast]

end AbsoluteHodge.Proofs.Section4DyadicRat
end
