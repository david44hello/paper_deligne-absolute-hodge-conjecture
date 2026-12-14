/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AbsoluteHodge.Defs.Core

/-! # Section 5 Active-Flag & Tensor Bookkeeping Proofs -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Proofs.Section5ActiveFlag

open Finset

private lemma int_two_dvd_of_padicInt_dvd (k : ℤ) (hdvd : (2 : ℤ_[2]) ∣ (k : ℤ_[2])) :
    (2 : ℤ) ∣ k := by
  have hmem : (k : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} := by
    simpa [Ideal.mem_span_singleton] using hdvd
  have hnorm : ‖(k : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(1 : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (k : ℤ_[2]) 1).mpr hmem
  rw [PadicInt.norm_def, PadicInt.coe_intCast] at hnorm
  simpa using (Padic.norm_int_le_pow_iff_dvd (p := 2) k 1).mp hnorm

private lemma padicInt_isUnit_of_odd (d : ℕ) (hodd : Odd d) :
    IsUnit (d : ℤ_[2]) := by
  have hd_ne_nat : d ≠ 0 := by rcases hodd with ⟨m, rfl⟩; omega
  have hd_ne : (d : ℤ_[2]) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne_nat
  have hspec := PadicInt.unitCoeff_spec hd_ne
  cases hv : (d : ℤ_[2]).valuation with
  | zero =>
    rw [hv, pow_zero, mul_one] at hspec
    rw [hspec]
    exact Units.isUnit _
  | succ k =>
    have h2dvd : (2 : ℤ_[2]) ∣ (d : ℤ_[2]) := by
      refine ⟨(PadicInt.unitCoeff hd_ne : ℤ_[2]) * (2 : ℤ_[2]) ^ k, ?_⟩
      calc (d : ℤ_[2])
          = (PadicInt.unitCoeff hd_ne : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ (d : ℤ_[2]).valuation := hspec
        _ = (PadicInt.unitCoeff hd_ne : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ (k + 1) := by rw [hv]
        _ = (2 : ℤ_[2]) * ((PadicInt.unitCoeff hd_ne : ℤ_[2]) * (2 : ℤ_[2]) ^ k) := by
            rw [pow_succ]; push_cast; ring
    have h2z : (2 : ℤ) ∣ (d : ℤ) := int_two_dvd_of_padicInt_dvd (d : ℤ) (by simpa using h2dvd)
    have h2n : 2 ∣ d := Int.ofNat_dvd.mp (by simpa using h2z)
    rcases hodd with ⟨m, rfl⟩
    omega

private lemma graph_last_coord_one_iff {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (x u : V) :
    (((x, (1 : k)) : V × k) ∈ Submodule.span k {((u, (1 : k)) : V × k)} ↔ x = u) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one] at h1 h2
    rw [h2, one_smul] at h1
    exact h1.symm
  · intro h
    refine ⟨1, ?_⟩
    rw [one_smul, h]

theorem odd_denominator_saturated_line_and_dr_lock_proof :
    (∀ {r : ℕ} (w : Fin r → ℚ),
      (∀ i : Fin r, ∃ z : ℤ_[2], (z : ℚ_[2]) = algebraMap ℚ ℚ_[2] (w i)) →
      ∃ d : ℕ, 0 < d ∧ Odd d ∧ IsUnit (d : ℤ_[2]) ∧
        (∀ i : Fin r, ∃ k : ℤ, (d : ℚ) * w i = (k : ℚ)) ∧
        ∀ d' : ℕ, 0 < d' → (∀ i : Fin r, ∃ k : ℤ, (d' : ℚ) * w i = (k : ℚ)) → d ≤ d') ∧
    (∀ {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x u : V),
      (((x, (1 : k)) : V × k) ∈ Submodule.span k {((u, (1 : k)) : V × k)} ↔ x = u)) ∧
    (∀ {k V₁ V₂ : Type*} [Field k] [AddCommGroup V₁] [Module k V₁]
      [AddCommGroup V₂] [Module k V₂]
      (B0 η1 η2 sizeRes1 sizeRes2 : ℝ) (u1 : V₁) (x u2 : V₂),
      0 < η1 →
      sizeRes1 = wireFlagSize B0 1 0 η1 (activeFlagGraphHeight k u1 u1) 0 →
      sizeRes2 = wireFlagSize B0 1 0 η2 (activeFlagGraphHeight k x u2) 0 →
      sizeRes1 = sizeRes2 →
      x = u2 ∧ η1 = η2) := by
  refine ⟨?_, fun x u => graph_last_coord_one_iff x u, ?_⟩
  · intro r w hint
    have hEx : ∃ d : ℕ, 0 < d ∧ ∀ i : Fin r, ∃ k : ℤ, (d : ℚ) * w i = (k : ℚ) := by
      refine ⟨∏ i : Fin r, (w i).den, ?_, ?_⟩
      · exact Finset.prod_pos (fun i _ => (w i).pos)
      · intro i
        have hdvd : (w i).den ∣ ∏ j : Fin r, (w j).den :=
          Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
        rcases hdvd with ⟨q, hq⟩
        refine ⟨(q : ℤ) * (w i).num, ?_⟩
        rw [hq, Nat.cast_mul, mul_comm ((w i).den : ℚ) (q : ℚ), mul_assoc, Rat.den_mul_eq_num]
        push_cast; ring
    classical
    let d : ℕ := Nat.find hEx
    have hd_spec : 0 < d ∧ ∀ i : Fin r, ∃ k : ℤ, (d : ℚ) * w i = (k : ℚ) := Nat.find_spec hEx
    have hd_min : ∀ d' : ℕ, 0 < d' → (∀ i : Fin r, ∃ k : ℤ, (d' : ℚ) * w i = (k : ℚ)) → d ≤ d' :=
      fun d' hpos hmul => Nat.find_min' hEx ⟨hpos, hmul⟩
    have hd_odd : Odd d := by
      by_contra hnodd
      have h2dvd : 2 ∣ d := by
        rcases Nat.even_or_odd d with hev | hodd
        · exact even_iff_two_dvd.mp hev
        · exact False.elim (hnodd hodd)
      rcases h2dvd with ⟨d', hd'⟩
      have hd'_pos : 0 < d' := by omega
      have hd'_mul : ∀ i : Fin r, ∃ k' : ℤ, (d' : ℚ) * w i = (k' : ℚ) := by
        intro i
        rcases hd_spec.2 i with ⟨k, hk⟩
        rcases hint i with ⟨z, hz⟩
        have hpadic_int : (k : ℤ_[2]) = (2 : ℤ_[2]) * ((d' : ℤ_[2]) * z) := by
          have hq2 := congrArg (algebraMap ℚ ℚ_[2]) hk
          rw [hd'] at hq2
          simp only [Nat.cast_mul, Nat.cast_ofNat, map_mul, map_ofNat, map_natCast, map_intCast] at hq2
          rw [← hz] at hq2
          apply Subtype.ext
          push_cast
          rw [← mul_assoc]
          exact hq2.symm
        have h2k : (2 : ℤ) ∣ k := int_two_dvd_of_padicInt_dvd k ⟨(d' : ℤ_[2]) * z, hpadic_int⟩
        rcases h2k with ⟨k', hk'⟩
        refine ⟨k', ?_⟩
        rw [hd', hk'] at hk
        push_cast at hk
        linarith
      have hle : d ≤ d' := hd_min d' hd'_pos hd'_mul
      omega
    exact ⟨d, hd_spec.1, hd_odd, padicInt_isUnit_of_odd d hd_odd, hd_spec.2, hd_min⟩
  · intro k V₁ V₂ _ _ _ _ _ B0 η1 η2 sizeRes1 sizeRes2 u1 x u2 hη1 hF1 hF2 hEq
    have hh1 : activeFlagGraphHeight k u1 u1 = 1 := by
      simp [activeFlagGraphHeight, (graph_last_coord_one_iff u1 u1).mpr rfl]
    rw [hh1] at hF1
    unfold wireFlagSize at hF1 hF2
    by_cases hmem : ((x, (1 : k)) : V₂ × k) ∈ Submodule.span k {((u2, (1 : k)) : V₂ × k)}
    · have hh2 : activeFlagGraphHeight k x u2 = 1 := by
        simp [activeFlagGraphHeight, hmem]
      rw [hh2] at hF2
      exact ⟨(graph_last_coord_one_iff x u2).mp hmem, by linarith⟩
    · have hh2 : activeFlagGraphHeight k x u2 = 0 := by
        simp [activeFlagGraphHeight, hmem]
      rw [hh2] at hF2
      linarith

theorem poincare_kunneth_weight_zero_tensor_bookkeeping_proof :
    (∀ {A B : ℕ} (rDeg : Fin A → ℕ) (sDeg dDim : Fin B → ℕ) (nTwist : ℤ),
      (∀ b : Fin B, sDeg b ≤ 2 * dDim b) →
      (∑ a : Fin A, (rDeg a : ℤ)) - (∑ b : Fin B, (sDeg b : ℤ)) = 2 * nTwist →
      let P : ℤ := nTwist + ∑ b : Fin B, (dDim b : ℤ)
      let R : ℤ := (∑ a : Fin A, (rDeg a : ℤ)) + ∑ b : Fin B, ((2 * dDim b - sDeg b : ℕ) : ℤ)
      R = 2 * P ∧ 0 ≤ P) ∧
    (∀ {V VdR : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup VdR] [Module ℚ VdR]
      (TB TB' : Submodule ℚ V) (TdR TdR' : Submodule ℚ VdR)
      (c : V →ₗ[ℚ] VdR),
      IsCompl TB TB' → IsCompl TdR TdR' → Function.Injective c →
      (∀ x ∈ TB, c x ∈ TdR) → (∀ x ∈ TB', c x ∈ TdR') →
      ∀ x : V, c x ∈ TdR → x ∈ TB) := by
  refine ⟨?_, ?_⟩
  · intro A B rDeg sDeg dDim nTwist hs hW
    dsimp only
    have hsum_sub :
        (∑ b : Fin B, ((2 * dDim b - sDeg b : ℕ) : ℤ)) =
          2 * (∑ b : Fin B, (dDim b : ℤ)) - (∑ b : Fin B, (sDeg b : ℤ)) := by
      have hterm : ∀ b : Fin B, ((2 * dDim b - sDeg b : ℕ) : ℤ) =
          2 * (dDim b : ℤ) - (sDeg b : ℤ) := by
        intro b
        rw [Int.ofNat_sub (hs b)]
        push_cast; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hR_eq :
        (∑ a : Fin A, (rDeg a : ℤ)) + (∑ b : Fin B, ((2 * dDim b - sDeg b : ℕ) : ℤ)) =
          2 * (nTwist + ∑ b : Fin B, (dDim b : ℤ)) := by
      rw [hsum_sub]; linarith
    have hR_nonneg :
        (0 : ℤ) ≤ (∑ a : Fin A, (rDeg a : ℤ)) + (∑ b : Fin B, ((2 * dDim b - sDeg b : ℕ) : ℤ)) := by
      apply add_nonneg
      · exact Finset.sum_nonneg (fun a _ => Int.natCast_nonneg _)
      · exact Finset.sum_nonneg (fun b _ => Int.natCast_nonneg _)
    exact ⟨hR_eq, by linarith⟩
  · intro V VdR _ _ _ _ TB TB' TdR TdR' c hSplitB hSplitdR hc_inj hcT hcT' x hcx
    have hmem_sup : x ∈ TB ⊔ TB' := by
      rw [hSplitB.sup_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hmem_sup with ⟨x1, hx1, x2, hx2, rfl⟩
    have hcx2_dR : c x2 ∈ TdR := by
      have hsub : c x1 + c x2 - c x1 = c x2 := by abel
      rw [← hsub]
      rw [map_add] at hcx
      exact TdR.sub_mem hcx (hcT x1 hx1)
    have hcx2_dR' : c x2 ∈ TdR' := hcT' x2 hx2
    have hcx2_zero : c x2 = 0 := by
      have hmem_inf : c x2 ∈ TdR ⊓ TdR' := ⟨hcx2_dR, hcx2_dR'⟩
      rw [hSplitdR.inf_eq_bot] at hmem_inf
      exact (Submodule.mem_bot ℚ).mp hmem_inf
    have hx2_zero : x2 = 0 := hc_inj (by rwa [map_zero])
    simpa [hx2_zero] using hx1

end AbsoluteHodge.Proofs.Section5ActiveFlag
end
