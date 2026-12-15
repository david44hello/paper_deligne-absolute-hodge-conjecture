/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AbsoluteHodge.Defs.Core
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-! # Appendix A Proofs: Paired Realizations and Non-Circular Flag Generation

Pure-Mathlib proofs of the five Appendix A algebraic engines: rational Kummer path difference
and splitting, homogeneous-degree Taylor separation via Vandermonde inversion, differential
operator commutator rigidity (`ad_s^r(∂_s^r) = r!`, single-jump vanishing, and graph-induced
loss drop), Griffiths transversality closure under filtration operations, and adapted-basis
flag reconstruction. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Proofs.AppendixPairedFlags

open Finset Polynomial Matrix

private lemma iterCommX_add {k : Type*} [CommRing k] (n : ℕ)
    (S T : Polynomial k →ₗ[k] Polynomial k) :
    iterCommX n (S + T) = iterCommX n S + iterCommX n T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterCommX, ih, LinearMap.add_comp, LinearMap.comp_add]
    abel

private lemma iterCommX_nsmul {k : Type*} [CommRing k] (n m : ℕ)
    (T : Polynomial k →ₗ[k] Polynomial k) :
    iterCommX n (m • T) = m • iterCommX n T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterCommX, ih]
    apply LinearMap.ext
    intro p
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply, smul_sub, mul_smul_comm]

private lemma iterCommX_succ_eq {k : Type*} [CommRing k] (n : ℕ)
    (T : Polynomial k →ₗ[k] Polynomial k) :
    iterCommX (n + 1) T = iterCommX n (iterCommX 1 T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (iterCommX (n + 1) T).comp (LinearMap.mulLeft k Polynomial.X) -
        (LinearMap.mulLeft k Polynomial.X).comp (iterCommX (n + 1) T) =
      (iterCommX n (iterCommX 1 T)).comp (LinearMap.mulLeft k Polynomial.X) -
        (LinearMap.mulLeft k Polynomial.X).comp (iterCommX n (iterCommX 1 T))
    rw [ih]

private lemma iterDerivLin_mul_X {k : Type*} [CommRing k] :
    ∀ (r : ℕ) (p : Polynomial k),
      iterDerivLin r (Polynomial.X * p) =
        Polynomial.X * iterDerivLin r p + r • iterDerivLin (r - 1) p := by
  intro r
  induction r with
  | zero =>
    intro p
    simp [iterDerivLin]
  | succ r ih =>
    intro p
    change Polynomial.derivative (iterDerivLin r (Polynomial.X * p)) =
      Polynomial.X * Polynomial.derivative (iterDerivLin r p) + (r + 1) • iterDerivLin r p
    rw [ih p]
    cases r with
    | zero =>
      simp only [iterDerivLin, LinearMap.id_apply, zero_smul, add_zero, Polynomial.derivative_mul,
        Polynomial.derivative_X, one_mul]
      ring
    | succ r' =>
      simp only [Nat.add_sub_cancel, map_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        one_mul, map_nsmul]
      change iterDerivLin (r' + 1) p + Polynomial.X * Polynomial.derivative (iterDerivLin (r' + 1) p) +
          (r' + 1) • iterDerivLin (r' + 1) p =
        Polynomial.X * Polynomial.derivative (iterDerivLin (r' + 1) p) +
          (r' + 1 + 1) • iterDerivLin (r' + 1) p
      simp only [add_nsmul, one_nsmul]
      abel

private lemma commX_iterDerivLin {k : Type*} [CommRing k] (r : ℕ) :
    iterCommX 1 (iterDerivLin (k := k) (r + 1)) = (r + 1) • iterDerivLin (k := k) r := by
  apply LinearMap.ext
  intro p
  simp only [iterCommX, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply]
  rw [iterDerivLin_mul_X (r + 1) p]
  simp

theorem kummer_path_difference_and_splitting_proof :
    (∀ {M : Type*} [AddCommGroup M] (b1 c0 cy : M),
      (c0 - b1) - (cy - b1) = c0 - cy) ∧
    (∀ (k : Type*) [Field k] [CharZero k],
      ((2 : k)⁻¹ • kummerSqMap k).comp (kummerLoopIncl k) = LinearMap.id) ∧
    (∀ {k : Type*} [Field k] [CharZero k] (c : k),
      (Polynomial.C c * Polynomial.X - Polynomial.C (c ^ 2 / 2) * Polynomial.X ^ 2) -
        (Polynomial.X - Polynomial.C (1 / 2 : k) * Polynomial.X ^ 2) *
          (Polynomial.C c + Polynomial.C (c * (1 - c) / 2) * Polynomial.X) =
        Polynomial.C (c * (1 - c) / 4) * Polynomial.X ^ 3 ∧
      (Polynomial.X ^ 2 - Polynomial.C (1 / 2 : k) * Polynomial.X ^ 4) -
        (Polynomial.X - Polynomial.C (1 / 2 : k) * Polynomial.X ^ 2) *
          (Polynomial.X + Polynomial.C (1 / 2 : k) * Polynomial.X ^ 2) =
        Polynomial.C (-(1 / 4 : k)) * Polynomial.X ^ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ b1 c0 cy
    abel
  · intro k _ _
    apply LinearMap.ext
    intro l
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      kummerSqMap, kummerLoopIncl, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    have h2 : (2 : k) ≠ 0 := two_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  · intro k _ _ c
    constructor
    · have hc1 : Polynomial.C (c ^ 2 / 2) = Polynomial.C c ^ 2 * Polynomial.C (1 / 2 : k) := by
        rw [← Polynomial.C_pow, ← Polynomial.C_mul]; congr 1; ring
      have hc2 : Polynomial.C (c * (1 - c) / 2) =
          Polynomial.C c * (1 - Polynomial.C c) * Polynomial.C (1 / 2 : k) := by
        rw [← Polynomial.C_1, ← Polynomial.C_sub, ← Polynomial.C_mul, ← Polynomial.C_mul]
        congr 1; ring
      have hc3 : Polynomial.C (c * (1 - c) / 4) =
          Polynomial.C c * (1 - Polynomial.C c) * Polynomial.C (1 / 2 : k) ^ 2 := by
        rw [← Polynomial.C_1, ← Polynomial.C_sub, ← Polynomial.C_mul,
          ← Polynomial.C_pow, ← Polynomial.C_mul]
        congr 1; ring
      rw [hc1, hc2, hc3]
      ring
    · have hhalf : Polynomial.C (1 / 2 : k) = 2 * Polynomial.C (1 / 4 : k) := by
        rw [← Polynomial.C_ofNat 2, ← Polynomial.C_mul]; congr 1; ring
      have hsq : Polynomial.C (1 / 2 : k) ^ 2 = Polynomial.C (1 / 4 : k) := by
        rw [← Polynomial.C_pow]; congr 1; ring
      have hc4 : Polynomial.C (-(1 / 4 : k)) = -Polynomial.C (1 / 4 : k) := Polynomial.C_neg
      have hring :
          (Polynomial.X ^ 2 - Polynomial.C (1 / 2 : k) * Polynomial.X ^ 4) -
            (Polynomial.X - Polynomial.C (1 / 2 : k) * Polynomial.X ^ 2) *
              (Polynomial.X + Polynomial.C (1 / 2 : k) * Polynomial.X ^ 2) =
          (Polynomial.C (1 / 2 : k) ^ 2 - Polynomial.C (1 / 2 : k)) * Polynomial.X ^ 4 := by ring
      rw [hring, hsq, hhalf, hc4]
      ring

theorem homogeneous_degree_taylor_separation_proof
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (q : ℕ) (a : Fin (q + 1) → V)
    (hVanish : ∀ lam : ℚ, ∑ r : Fin (q + 1), (lam ^ (r : ℕ)) • a r = 0) :
    ∀ r : Fin (q + 1), a r = 0 := by
  let v : Fin (q + 1) → ℚ := fun i => (i : ℚ)
  let M : Matrix (Fin (q + 1)) (Fin (q + 1)) ℚ := Matrix.vandermonde v
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hlt : (i : ℚ) < (j : ℚ) := Nat.cast_lt.mpr (Fin.lt_def.mp hij)
    exact sub_ne_zero.mpr (ne_of_gt hlt)
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  intro k
  have hlin : ∑ i : Fin (q + 1), (M⁻¹ k i) • (∑ r : Fin (q + 1), (v i ^ (r : ℕ)) • a r) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hVanish (v i), smul_zero]
  have hrearr :
      ∑ i : Fin (q + 1), (M⁻¹ k i) • (∑ r : Fin (q + 1), (v i ^ (r : ℕ)) • a r) =
        ∑ r : Fin (q + 1), ((M⁻¹ * M) k r) • a r := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  rw [hrearr, hinv] at hlin
  simpa [Matrix.one_apply] using hlin

theorem differential_operator_commutator_rigidity_proof :
    (∀ {k : Type*} [CommRing k] (r : ℕ) (p : Polynomial k),
      iterCommX r (iterDerivLin r) p = ((Nat.factorial r : ℕ) : k) • p) ∧
    (∀ {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
      (T : V →ₗ[k] V),
      (∀ (j0 j : ℤ) (v : V),
        v ∈ (singleJumpFiltration k V j0).step j →
        T v ∈ (singleJumpFiltration k V j0).step (j + 1)) →
      T = 0) ∧
    (∀ {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
      (T A : V →ₗ[k] V) (P : DecFiltration k V) (m : ℤ),
      (∀ j : ℤ, ∀ u ∈ P.step j, A u ∈ P.step j) →
      (∀ (j : ℤ) (v : V), v ∈ P.step j →
        ∃ w u u' : V,
          u ∈ P.step (j + 1 - m) ∧ u' ∈ P.step (j + 1 - m) ∧
          T v = w + u ∧ T (A v) = A w + u') →
      ∀ j : ℤ, ∀ v ∈ P.step j, (T.comp A - A.comp T) v ∈ P.step (j - (m - 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ r
    induction r with
    | zero =>
      intro p
      simp [iterCommX, iterDerivLin]
    | succ r ih =>
      intro p
      rw [iterCommX_succ_eq r (iterDerivLin (r + 1)), commX_iterDerivLin r, iterCommX_nsmul]
      simp only [LinearMap.smul_apply, ih p, Nat.factorial_succ, Nat.cast_mul, mul_smul]
      have hns : ∀ (n : ℕ) (q : Polynomial k), n • q = (n : k) • q := fun n q => by
        simp [nsmul_eq_mul, Polynomial.smul_eq_C_mul]
      exact hns (r + 1) _
  · intro k V _ _ _ T hT
    ext v
    have hv : v ∈ (singleJumpFiltration k V 0).step 0 := by
      simp [singleJumpFiltration]
    have hTv := hT 0 0 v hv
    simpa [singleJumpFiltration] using hTv
  · intro k V _ _ _ T A P m hA hGraph j v hv
    rcases hGraph j v hv with ⟨w, u, u', hu, hu', hTv, hTAv⟩
    have hidx : j + 1 - m = j - (m - 1) := by ring
    have hAu : A u ∈ P.step (j + 1 - m) := hA (j + 1 - m) u hu
    have hsub : u' - A u ∈ P.step (j + 1 - m) := (P.step (j + 1 - m)).sub_mem hu' hAu
    have heq : (T.comp A - A.comp T) v = u' - A u := by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, hTAv, hTv, map_add]
      abel
    rw [heq, ← hidx]
    exact hsub

theorem griffiths_transversality_closure_proof
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (DV : V →ₗ[k] V) (DW : W →ₗ[k] W)
    (P Q : DecFiltration k V) (hP : IsGriffithsTransverse DV P) (hQ : IsGriffithsTransverse DV Q)
    (φ : V →ₗ[k] W) (hComm : ∀ v, DW (φ v) = φ (DV v)) :
    (∀ j : ℤ, ∀ v ∈ P.step j ⊔ Q.step j, DV v ∈ P.step (j - 1) ⊔ Q.step (j - 1)) ∧
    (∀ j : ℤ, ∀ v ∈ P.step j ⊓ Q.step j, DV v ∈ P.step (j - 1) ⊓ Q.step (j - 1)) ∧
    (∀ j : ℤ, ∀ w ∈ (P.step j).map φ, DW w ∈ (P.step (j - 1)).map φ) ∧
    (∀ (R : DecFiltration k W), IsGriffithsTransverse DW R →
      ∀ j : ℤ, ∀ v ∈ (R.step j).comap φ, DV v ∈ (R.step (j - 1)).comap φ) ∧
    (∀ (r : ℕ) (j : ℤ) (v : V), v ∈ P.step j → (DV ^ r) v ∈ P.step (j - (r : ℤ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j v hv
    rcases Submodule.mem_sup.mp hv with ⟨vp, hvp, vq, hvq, rfl⟩
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨DV vp, hP j vp hvp, DV vq, hQ j vq hvq, rfl⟩
  · intro j v hv
    exact ⟨hP j v hv.1, hQ j v hv.2⟩
  · intro j w hw
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact Submodule.mem_map.mpr ⟨DV v, hP j v hv, (hComm v).symm⟩
  · intro R hR j v hv
    change φ (DV v) ∈ R.step (j - 1)
    rw [← hComm v]
    exact hR j (φ v) hv
  · intro r
    induction r with
    | zero =>
      intro j v hv
      simpa using hv
    | succ r ih =>
      intro j v hv
      have h1 : (DV ^ r) v ∈ P.step (j - (r : ℤ)) := ih j v hv
      have h2 : DV ((DV ^ r) v) ∈ P.step (j - (r : ℤ) - 1) := hP (j - (r : ℤ)) _ h1
      have hpow : (DV ^ (r + 1)) v = DV ((DV ^ r) v) := by
        rw [pow_succ']
        rfl
      have hidx : j - (r : ℤ) - 1 = j - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hpow, ← hidx]
      exact h2

theorem specialization_and_flag_forcing_reconstruction_proof
    {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {n : ℕ} (F : DecFiltration k V) (jMin jMax : ℤ) (_hj : jMin ≤ jMax)
    (basis : Fin n → V) (jump : Fin n → ℤ)
    (hAdapted : ∀ r : ℤ, jMin ≤ r → r ≤ jMax + 1 →
      F.step r = Submodule.span k {v | ∃ i : Fin n, r ≤ jump i ∧ v = basis i})
    (P : Fin n → DecFiltration k V)
    (hP_le : ∀ i : Fin n, ∀ r : ℤ, jMin ≤ r → r ≤ jump i →
      (P i).step r = Submodule.span k {basis i})
    (hP_gt : ∀ i : Fin n, ∀ r : ℤ, jump i < r → (P i).step r = ⊥) :
    (∀ r : ℤ, jMin ≤ r → r ≤ jMax + 1 →
      (⨆ i : Fin n, (P i).step r) = F.step r) ∧
    (∀ {VA V0 : Type*} [AddCommGroup VA] [Module k VA] [AddCommGroup V0] [Module k V0]
      (red : VA →ₗ[k] V0) (S₁ S₂ : Submodule k VA),
      S₁ ≤ S₂ → S₁.map red ≤ S₂.map red) := by
  constructor
  · intro r hr1 hr2
    rw [hAdapted r hr1 hr2]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      by_cases h : r ≤ jump i
      · rw [hP_le i r hr1 h]
        refine Submodule.span_mono ?_
        rintro v rfl
        exact ⟨i, h, rfl⟩
      · rw [hP_gt i r (lt_of_not_ge h)]
        exact bot_le
    · refine Submodule.span_le.mpr ?_
      rintro v ⟨i, hi, rfl⟩
      have hmem : basis i ∈ (P i).step r := by
        rw [hP_le i r hr1 hi]
        exact Submodule.subset_span rfl
      exact le_iSup (fun j : Fin n => (P j).step r) i hmem
  · intro VA V0 _ _ _ _ red S₁ S₂ hle
    exact Submodule.map_mono hle

end AbsoluteHodge.Proofs.AppendixPairedFlags
end
