/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import AbsoluteHodge.Defs.Core
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.PowerBasis
import Mathlib.Basic.Countable.Small
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic

/-! # Section 5 Proofs: Hodge-Locus Orbit Finiteness, Descent, and Mumford--Tate Conjugation

Pure-Mathlib proofs of the five Section 5 Hodge-loci and Mumford--Tate engines:
countable `Aut(ℂ/k₀)`-orbit implies algebraicity (Lemma 5.3), Baire maximality bijection
between irreducible components, finite-orbit and characteristic-zero Galois descent,
Tannakian stabilizer conjugation across complex de Rham and `2`-adic realizations, and
block-diagonal Mumford--Tate factor projection. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge.Proofs.Section5LociMT

open Set Polynomial
open scoped IntermediateField

private lemma ringEquiv_extend_to_complex
    {S₁ S₂ : Subring ℂ}
    (hAlg₁ : Algebra.IsAlgebraic S₁ ℂ) (hAlg₂ : Algebra.IsAlgebraic S₂ ℂ)
    (e : S₁ ≃+* S₂) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s : S₁, σ (s : ℂ) = (e s : ℂ) := by
  have : IsAlgClosure S₁ ℂ := ⟨inferInstance, hAlg₁⟩
  have : IsAlgClosure S₂ ℂ := ⟨inferInstance, hAlg₂⟩
  exact ⟨IsAlgClosure.equivOfEquiv (R := S₂) (S := S₁) ℂ ℂ e,
    fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

private lemma algEquiv_of_domain_equiv (k0 : Subfield ℂ)
    {S₁ S₂ : Subalgebra k0 ℂ}
    (hAlg₁ : Algebra.IsAlgebraic S₁ ℂ) (hAlg₂ : Algebra.IsAlgebraic S₂ ℂ)
    (e : S₁ ≃ₐ[k0] S₂) :
    ∃ σ : ℂ ≃ₐ[k0] ℂ, ∀ s : S₁, σ (s : ℂ) = (e s : ℂ) := by
  rcases ringEquiv_extend_to_complex (S₁ := S₁.toSubring) (S₂ := S₂.toSubring)
      hAlg₁ hAlg₂ e.toRingEquiv with ⟨σr, hσr⟩
  have hcomm : ∀ c : k0, σr (algebraMap k0 ℂ c) = algebraMap k0 ℂ c := by
    intro c
    have h1 := hσr (algebraMap k0 S₁ c)
    change σr (algebraMap k0 ℂ c) = (e (algebraMap k0 S₁ c) : ℂ) at h1
    rw [h1, e.commutes]
    rfl
  exact ⟨{ σr with commutes' := hcomm }, hσr⟩

private lemma mvpoly_shift_equiv {ι : Type*} (k0 : Subfield ℂ) [DecidableEq ι]
    (i0 : ι) (c : k0) :
    ∃ e : MvPolynomial ι k0 ≃ₐ[k0] MvPolynomial ι k0,
      e (MvPolynomial.X i0) = MvPolynomial.X i0 + MvPolynomial.C c := by
  let f : ι → MvPolynomial ι k0 := fun i =>
    if i = i0 then MvPolynomial.X i0 + MvPolynomial.C c else MvPolynomial.X i
  let g : ι → MvPolynomial ι k0 := fun i =>
    if i = i0 then MvPolynomial.X i0 - MvPolynomial.C c else MvPolynomial.X i
  let φ : MvPolynomial ι k0 →ₐ[k0] MvPolynomial ι k0 := MvPolynomial.aeval f
  let ψ : MvPolynomial ι k0 →ₐ[k0] MvPolynomial ι k0 := MvPolynomial.aeval g
  have hfg : ∀ p, φ (ψ p) = p := by
    intro p
    change (φ.comp ψ) p = AlgHom.id k0 (MvPolynomial ι k0) p
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, MvPolynomial.aeval_X, g]
    by_cases hi : i = i0
    · subst hi
      simp [f]
    · simp [hi, f]
  have hgf : ∀ p, ψ (φ p) = p := by
    intro p
    change (ψ.comp φ) p = AlgHom.id k0 (MvPolynomial ι k0) p
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, MvPolynomial.aeval_X, f]
    by_cases hi : i = i0
    · subst hi
      simp [g]
    · simp [hi, g]
  refine ⟨AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf), ?_⟩
  simp [φ, f]

private lemma isAlgebraic_of_subring_le {S₀ S₁ : Subring ℂ}
    (hle : S₀ ≤ S₁) (h0 : Algebra.IsAlgebraic S₀ ℂ) :
    Algebra.IsAlgebraic S₁ ℂ := by
  let f : S₀ →+* S₁ := Subring.inclusion hle
  refine ⟨fun z => ?_⟩
  rcases h0.isAlgebraic z with ⟨p, hp0, hpeval⟩
  refine ⟨p.map f, ?_, ?_⟩
  · intro hzero
    apply hp0
    ext n
    have hn := congrArg (fun q : Polynomial S₁ => q.coeff n) hzero
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
    exact congrArg (Subtype.val : S₁ → ℂ) hn
  · have hcomp : (algebraMap S₁ ℂ).comp f = algebraMap S₀ ℂ := by
      ext x; rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hpeval

private lemma subalgebra_toSubring_isAlgebraic {R : Type*} [CommRing R] [Algebra R ℂ]
    (S : Subalgebra R ℂ) (h : Algebra.IsAlgebraic S ℂ) :
    Algebra.IsAlgebraic S.toSubring ℂ := by
  let f : S →+* S.toSubring :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨fun z => ?_⟩
  rcases h.isAlgebraic z with ⟨p, hp0, hpeval⟩
  refine ⟨p.map f, ?_, ?_⟩
  · intro hzero
    apply hp0
    ext n
    have hn := congrArg (fun q : Polynomial S.toSubring => q.coeff n) hzero
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
    exact congrArg (Subtype.val : S.toSubring → ℂ) hn
  · have hcomp : (algebraMap S.toSubring ℂ).comp f = algebraMap S ℂ := by
      ext x; rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hpeval

private lemma subalgebra_adjoin_isAlgebraic_subring (k0 : Subfield ℂ)
    (K : IntermediateField k0 ℂ) (sT : Set ℂ)
    (hb : IsTranscendenceBasis k0 (Subtype.val : sT → ℂ)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (Subtype.val : sT → ℂ))).toSubring ℂ := by
  let b : sT → ℂ := Subtype.val
  let S0 : Subalgebra k0 ℂ := Algebra.adjoin k0 (Set.range b)
  let S1 : Subalgebra K ℂ := Algebra.adjoin K (Set.range b)
  have hle : S0.toSubring ≤ S1.toSubring := by
    intro x hx
    exact Algebra.adjoin_induction (fun y hy => Algebra.subset_adjoin hy)
      (fun r => S1.algebraMap_mem (algebraMap k0 K r))
      (fun _ _ _ _ ha hb' => S1.add_mem ha hb')
      (fun _ _ _ _ ha hb' => S1.mul_mem ha hb') hx
  exact isAlgebraic_of_subring_le hle (subalgebra_toSubring_isAlgebraic S0 hb.isAlgebraic)

private lemma extend_intermediateField_equiv (k0 : Subfield ℂ)
    {K₁ K₂ : IntermediateField k0 ℂ}
    (hK₁ : Algebra.IsAlgebraic k0 K₁) (hK₂ : Algebra.IsAlgebraic k0 K₂)
    (e0 : K₁ ≃ₐ[k0] K₂) :
    ∃ σ : ℂ ≃ₐ[k0] ℂ, ∀ y : K₁, σ (y : ℂ) = (e0 y : ℂ) := by
  classical
  have : Algebra.IsAlgebraic k0 K₁ := hK₁
  have : Algebra.IsAlgebraic k0 K₂ := hK₂
  rcases exists_isTranscendenceBasis k0 (A := ℂ) with ⟨sT, hb⟩
  let b : sT → ℂ := Subtype.val
  have hind1 : AlgebraicIndependent K₁ b := hb.1.extendScalars K₁
  have hind2 : AlgebraicIndependent K₂ b := hb.1.extendScalars K₂
  let S1 : Subalgebra K₁ ℂ := Algebra.adjoin K₁ (Set.range b)
  let S2 : Subalgebra K₂ ℂ := Algebra.adjoin K₂ (Set.range b)
  have hS1_alg : Algebra.IsAlgebraic S1.toSubring ℂ :=
    subalgebra_adjoin_isAlgebraic_subring k0 K₁ sT hb
  have hS2_alg : Algebra.IsAlgebraic S2.toSubring ℂ :=
    subalgebra_adjoin_isAlgebraic_subring k0 K₂ sT hb
  let ePoly : MvPolynomial sT K₁ ≃+* MvPolynomial sT K₂ :=
    MvPolynomial.mapEquiv sT e0.toRingEquiv
  let eS_ring : S1.toSubring ≃+* S2.toSubring :=
    (hind1.aevalEquiv.symm.toRingEquiv.trans ePoly).trans hind2.aevalEquiv.toRingEquiv
  rcases ringEquiv_extend_to_complex hS1_alg hS2_alg eS_ring with ⟨σr, hσr⟩
  have hσ_sub : ∀ y : K₁, σr (y : ℂ) = (e0 y : ℂ) := by
    intro y
    have h1 := hσr ⟨(y : ℂ), S1.algebraMap_mem y⟩
    have hy1 : hind1.aevalEquiv.symm ⟨(y : ℂ), S1.algebraMap_mem y⟩ = MvPolynomial.C y := by
      apply hind1.aevalEquiv.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      change (y : ℂ) = MvPolynomial.aeval b (MvPolynomial.C y)
      simp
    have hpoly : ePoly (MvPolynomial.C y) = MvPolynomial.C (e0 y) := by
      change MvPolynomial.map e0.toRingHom (MvPolynomial.C y) = MvPolynomial.C (e0 y)
      exact MvPolynomial.map_C e0.toRingHom y
    have hval : (eS_ring ⟨(y : ℂ), S1.algebraMap_mem y⟩ : ℂ) = (e0 y : ℂ) := by
      change (hind2.aevalEquiv (ePoly (hind1.aevalEquiv.symm ⟨(y : ℂ), S1.algebraMap_mem y⟩)) : ℂ) =
        (e0 y : ℂ)
      rw [hy1, hpoly]
      change MvPolynomial.aeval b (MvPolynomial.C (e0 y)) = (e0 y : ℂ)
      simp
    exact h1.trans hval
  have hcomm : ∀ c : k0, σr (algebraMap k0 ℂ c) = algebraMap k0 ℂ c := by
    intro c
    have hc := hσ_sub (algebraMap k0 K₁ c)
    rw [e0.commutes] at hc
    exact hc
  exact ⟨{ σr with commutes' := hcomm }, hσ_sub⟩

private lemma countable_algebraic_over_countable {k0 : Subfield ℂ}
    {S : Subalgebra k0 ℂ} (hS : Countable S) (hAlg : Algebra.IsAlgebraic S ℂ) :
    False := by
  have : Countable S := hS
  let toF : Polynomial S → (ℕ →₀ S) :=
    fun p => Finsupp.onFinset p.support (fun n => p.coeff n)
      (fun n hn => Polynomial.mem_support_iff.mpr hn)
  have htoF_inj : Function.Injective toF := fun p q h =>
    Polynomial.ext fun n => by
      have hn := congrArg (fun f : ℕ →₀ S => f n) h
      simpa only [toF, Finsupp.onFinset_apply] using hn
  have : Countable (Polynomial S) := htoF_inj.countable
  have hcov : (Set.univ : Set ℂ) ⊆
      ⋃ p : {p : Polynomial S // p ≠ 0}, {z : ℂ | Polynomial.aeval z p.1 = 0} := by
    intro z _
    rcases hAlg.isAlgebraic z with ⟨p, hp0, hpeval⟩
    exact Set.mem_iUnion.mpr ⟨⟨p, hp0⟩, hpeval⟩
  have hcount_union :
      (⋃ p : {p : Polynomial S // p ≠ 0}, {z : ℂ | Polynomial.aeval z p.1 = 0}).Countable := by
    refine Set.countable_iUnion fun p => ?_
    have hmap_ne : p.1.map (algebraMap S ℂ) ≠ 0 := by
      intro hzero
      apply p.2
      ext n
      have hn := congrArg (fun q : Polynomial ℂ => q.coeff n) hzero
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
      exact hn
    have hsub : {z : ℂ | Polynomial.aeval z p.1 = 0} ⊆
        ((p.1.map (algebraMap S ℂ)).roots.toFinset : Set ℂ) := by
      intro z hz
      simp only [Set.mem_ofPred_eq, Polynomial.aeval_def, ← Polynomial.eval_map] at hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap_ne]
      exact hz
    exact ((p.1.map (algebraMap S ℂ)).roots.toFinset.countable_toSet).mono hsub
  exact not_countable_complex (hcount_union.mono hcov)

private lemma stabilizer_map_eq
    {G1 G2 T1 T2 : Type*} [Group G1] [Group G2] [MulAction G1 T1] [MulAction G2 T2]
    (eG : G1 ≃* G2) (eT : T1 ≃ T2)
    (heq : ∀ g t, eG g • eT t = eT (g • t)) (S : Set T1) :
    (tensorStabilizer S).map eG.toMonoidHom = tensorStabilizer (eT '' S) := by
  ext g2
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, tensorStabilizer, Subgroup.mem_mk,
    Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g1, hg1, rfl⟩ t2 ⟨t1, ht1, rfl⟩
    rw [heq, hg1 t1 ht1]
  · intro hg2
    refine ⟨eG.symm g2, ?_, eG.apply_symm_apply g2⟩
    intro t1 ht1
    apply eT.injective
    rw [← heq, eG.apply_symm_apply]
    exact hg2 (eT t1) ⟨t1, ht1, rfl⟩

theorem countable_orbit_implies_algebraic_proof
    (k0 : Subfield ℂ) (x : ℂ)
    (hCount : (Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => σ x)).Countable) :
    IsAlgebraic k0 x := by
  classical
  by_contra hNotAlg
  have hxTrans : Transcendental k0 x := hNotAlg
  have hindSingle : AlgebraicIndepOn k0 (id : ℂ → ℂ) ({x} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_iff_injective_aeval]
    let : Unique ({x} : Set ℂ) :=
      { default := ⟨x, rfl⟩
        uniq := fun ⟨y, hy⟩ => Subtype.ext hy }
    let ePoly : MvPolynomial ({x} : Set ℂ) k0 ≃ₐ[k0] Polynomial k0 :=
      MvPolynomial.uniqueAlgEquiv k0 ({x} : Set ℂ)
    have hcomp : MvPolynomial.aeval (fun i : ({x} : Set ℂ) => id (i : ℂ)) =
        (Polynomial.aeval x).comp ePoly.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro ⟨y, hy⟩
      subst hy
      simp [ePoly]
    rw [hcomp]
    have haeval_inj : Function.Injective (Polynomial.aeval (R := k0) x) := by
      intro p q hpq
      have hsub : Polynomial.aeval x (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      by_contra hne
      exact hxTrans ⟨p - q, sub_ne_zero.mpr hne, hsub⟩
    exact haeval_inj.comp ePoly.injective
  rcases exists_isTranscendenceBasis_superset (R := k0) (A := ℂ) hindSingle with
    ⟨s, hxs, hb⟩
  have hx_mem : x ∈ s := hxs rfl
  let i0 : s := ⟨x, hx_mem⟩
  let b : s → ℂ := Subtype.val
  have hb_tb : IsTranscendenceBasis k0 b := hb
  let S : Subalgebra k0 ℂ := Algebra.adjoin k0 (Set.range b)
  have hS_alg : Algebra.IsAlgebraic S ℂ := hb_tb.isAlgebraic
  have hextend : ∀ (e : MvPolynomial s k0 ≃ₐ[k0] MvPolynomial s k0),
      ∃ σ : ℂ ≃ₐ[k0] ℂ, σ x = MvPolynomial.aeval b (e (MvPolynomial.X i0)) := by
    intro e
    let eS : S ≃ₐ[k0] S := (hb_tb.1.aevalEquiv.symm.trans e).trans hb_tb.1.aevalEquiv
    rcases algEquiv_of_domain_equiv k0 hS_alg hS_alg eS with ⟨σ, hσ⟩
    refine ⟨σ, ?_⟩
    have hxi : (hb_tb.1.aevalEquiv (MvPolynomial.X i0) : ℂ) = x := by
      change MvPolynomial.aeval b (MvPolynomial.X i0) = x
      simp [b, i0]
    calc
      σ x = σ (hb_tb.1.aevalEquiv (MvPolynomial.X i0) : ℂ) := by rw [hxi]
      _ = (eS (hb_tb.1.aevalEquiv (MvPolynomial.X i0)) : ℂ) := hσ _
      _ = MvPolynomial.aeval b (e (MvPolynomial.X i0)) := by
        simp only [eS, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
        rfl
  by_cases hk0 : (k0 : Set ℂ).Countable
  · have hnot_count_s : ¬ Countable s := by
      intro hcs
      have : Countable k0 := Set.countable_coe_iff.mpr hk0
      have : Countable s := hcs
      let toF : MvPolynomial s k0 → ((s →₀ ℕ) →₀ k0) :=
        fun p => Finsupp.onFinset p.support (fun m => p.coeff m)
          (fun m hm => MvPolynomial.mem_support_iff.mpr hm)
      have htoF_inj : Function.Injective toF := fun p q h =>
        MvPolynomial.ext _ _ fun m => by
          have hm := congrArg (fun f : (s →₀ ℕ) →₀ k0 => f m) h
          simpa only [toF, Finsupp.onFinset_apply] using hm
      have : Countable (MvPolynomial s k0) := htoF_inj.countable
      have hS_count : Countable S :=
        (hb_tb.1.aevalEquiv.toEquiv.symm.injective).countable
      exact countable_algebraic_over_countable hS_count hS_alg
    have hsub : Set.range b ⊆ Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => σ x) := by
      rintro _ ⟨i, rfl⟩
      let e : MvPolynomial s k0 ≃ₐ[k0] MvPolynomial s k0 :=
        MvPolynomial.renameEquiv k0 (Equiv.swap i0 i)
      rcases hextend e with ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      dsimp only
      rw [hσ]
      simp [e, MvPolynomial.renameEquiv]
    have hrange_count : (Set.range b).Countable := hCount.mono hsub
    have hcs : Countable s := by
      rw [← Set.countable_coe_iff] at hrange_count
      exact (Set.rangeFactorization_injective.mpr Subtype.val_injective).countable
    exact hnot_count_s hcs
  · have hsub : Set.range (fun c : k0 => x + (c : ℂ)) ⊆
        Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => σ x) := by
      rintro _ ⟨c, rfl⟩
      rcases mvpoly_shift_equiv k0 i0 c with ⟨e, he⟩
      rcases hextend e with ⟨σ, hσ⟩
      refine ⟨σ, ?_⟩
      dsimp only
      rw [hσ, he, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      rfl
    have hrange_count : (Set.range (fun c : k0 => x + (c : ℂ))).Countable := hCount.mono hsub
    have hinj : Function.Injective (fun c : k0 => x + (c : ℂ)) := by
      intro c1 c2 h
      exact Subtype.ext (add_left_cancel h)
    have hck0 : Countable k0 := by
      rw [← Set.countable_coe_iff] at hrange_count
      exact (Set.rangeFactorization_injective.mpr hinj).countable
    exact hk0 (Set.countable_coe_iff.mp hck0)

theorem hodge_locus_baire_maximality_bijection_proof
    {X Y : Type*}
    (IsIrredX : Set X → Prop) (IsIrredY : Set Y → Prop)
    (HLX : Set X) (HLY : Set Y)
    (act : Set X → Set Y) (actInv : Set Y → Set X)
    (hLeft : ∀ W, actInv (act W) = W) (hRight : ∀ W, act (actInv W) = W)
    (hMono : ∀ W₁ W₂, W₁ ⊆ W₂ → act W₁ ⊆ act W₂)
    (hMonoInv : ∀ W₁ W₂, W₁ ⊆ W₂ → actInv W₁ ⊆ actInv W₂)
    (hIrred : ∀ W, IsIrredX W → IsIrredY (act W))
    (hIrredInv : ∀ W, IsIrredY W → IsIrredX (actInv W))
    (hHL : ∀ W, IsIrredX W → W ⊆ HLX → act W ⊆ HLY)
    (hHLInv : ∀ W, IsIrredY W → W ⊆ HLY → actInv W ⊆ HLX) :
    Set.BijOn act
      {W | IsMaxIrredComponent IsIrredX HLX W}
      {W | IsMaxIrredComponent IsIrredY HLY W} := by
  refine ⟨?_, ?_, ?_⟩
  · intro W ⟨hW_irred, hW_sub, hW_max⟩
    refine ⟨hIrred W hW_irred, hHL W hW_irred hW_sub, ?_⟩
    intro W' hW'_irred hW'_sub hsub
    have hinv_irred : IsIrredX (actInv W') := hIrredInv W' hW'_irred
    have hinv_sub : actInv W' ⊆ HLX := hHLInv W' hW'_irred hW'_sub
    have hW_le : W ⊆ actInv W' := by
      rw [← hLeft W]
      exact hMonoInv _ _ hsub
    have heq : actInv W' = W := hW_max (actInv W') hinv_irred hinv_sub hW_le
    calc
      W' = act (actInv W') := (hRight W').symm
      _ = act W := by rw [heq]
  · intro W₁ _ W₂ _ h
    calc
      W₁ = actInv (act W₁) := (hLeft W₁).symm
      _ = actInv (act W₂) := by rw [h]
      _ = W₂ := hLeft W₂
  · intro W' ⟨hW'_irred, hW'_sub, hW'_max⟩
    refine ⟨actInv W', ?_, hRight W'⟩
    refine ⟨hIrredInv W' hW'_irred, hHLInv W' hW'_irred hW'_sub, ?_⟩
    intro W hW_irred hW_sub hsub
    have hact_irred : IsIrredY (act W) := hIrred W hW_irred
    have hact_sub : act W ⊆ HLY := hHL W hW_irred hW_sub
    have hW'_le : W' ⊆ act W := by
      rw [← hRight W']
      exact hMono _ _ hsub
    have heq : act W = W' := hW'_max (act W) hact_irred hact_sub hW'_le
    calc
      W = actInv (act W) := (hLeft W).symm
      _ = actInv W' := by rw [heq]

theorem finite_orbit_and_char0_galois_descent_proof
    (k0 : Subfield ℂ) {Ω : Type*}
    (act : (ℂ ≃ₐ[k0] ℂ) → Ω → Ω)
    (hAct_id : ∀ w, act AlgEquiv.refl w = w)
    (hAct_mul : ∀ σ τ : ℂ ≃ₐ[k0] ℂ, ∀ w, act (σ.trans τ) w = act τ (act σ w))
    (W0 : Ω) (hOrbCount : (Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => act σ W0)).Countable)
    {m : ℕ} (c : Fin m → ℂ)
    (hStab : ∀ σ : ℂ ≃ₐ[k0] ℂ, act σ W0 = W0 ↔ ∀ i : Fin m, σ (c i) = c i) :
    (∀ i : Fin m, IsAlgebraic k0 (c i)) ∧
    (Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => act σ W0)).Finite ∧
    (∀ z : ℂ, (∀ σ : ℂ ≃ₐ[k0] ℂ, σ z = z) → z ∈ k0) := by
  classical
  have hAct_eq_iff : ∀ σ τ : ℂ ≃ₐ[k0] ℂ,
      act σ W0 = act τ W0 ↔ ∀ i : Fin m, σ (c i) = τ (c i) := by
    intro σ τ
    have hstep1 : act σ W0 = act τ W0 ↔ act (σ.trans τ.symm) W0 = W0 := by
      constructor
      · intro h
        rw [hAct_mul, h, ← hAct_mul, AlgEquiv.self_trans_symm, hAct_id]
      · intro h
        have h1 : act τ (act (σ.trans τ.symm) W0) = act τ W0 := congrArg (act τ) h
        have htr : (σ.trans τ.symm).trans τ = σ := by
          ext y; simp [AlgEquiv.trans_apply]
        rw [← hAct_mul, htr] at h1
        exact h1
    rw [hstep1, hStab (σ.trans τ.symm)]
    constructor
    · intro h i
      have hi := h i
      simp only [AlgEquiv.trans_apply] at hi
      exact τ.symm.injective (by simpa using hi)
    · intro h i
      simp only [AlgEquiv.trans_apply, h i, AlgEquiv.symm_apply_apply]
  have hAlg : ∀ i : Fin m, IsAlgebraic k0 (c i) := by
    intro i
    apply countable_orbit_implies_algebraic_proof k0 (c i)
    let orb := Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => act σ W0)
    have hsurj : ∃ f : orb → ℂ, Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => σ (c i)) ⊆ Set.range f := by
      let f : orb → ℂ := fun w => w.2.choose (c i)
      refine ⟨f, ?_⟩
      rintro _ ⟨σ, rfl⟩
      refine ⟨⟨act σ W0, ⟨σ, rfl⟩⟩, ?_⟩
      have hch : act (⟨act σ W0, ⟨σ, rfl⟩⟩ : orb).2.choose W0 = act σ W0 :=
        (⟨act σ W0, ⟨σ, rfl⟩⟩ : orb).2.choose_spec
      exact (hAct_eq_iff _ σ).mp hch i
    rcases hsurj with ⟨f, hf⟩
    have : Countable orb := Set.countable_coe_iff.mpr hOrbCount
    exact (Set.countable_range f).mono hf
  have hFin : (Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => act σ W0)).Finite := by
    let rootSet : Fin m → Set ℂ := fun i =>
      (((minpoly k0 (c i)).map (algebraMap k0 ℂ)).roots.toFinset : Set ℂ)
    have hroot_fin : ∀ i : Fin m, (rootSet i).Finite := fun i =>
      Finset.finite_toSet _
    let tupSet : Set (Fin m → ℂ) := {f | ∀ i, f i ∈ rootSet i}
    have htup_fin : tupSet.Finite := Set.Finite.pi' hroot_fin
    have hmem_tup : ∀ σ : ℂ ≃ₐ[k0] ℂ, (fun i => σ (c i)) ∈ tupSet := by
      intro σ i
      have hint : IsIntegral k0 (c i) := (hAlg i).isIntegral
      have hne : (minpoly k0 (c i)).map (algebraMap k0 ℂ) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero hint)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      have h0 : Polynomial.aeval (σ (c i)) (minpoly k0 (c i)) =
          σ (Polynomial.aeval (c i) (minpoly k0 (c i))) :=
        Polynomial.aeval_algHom_apply σ.toAlgHom (c i) (minpoly k0 (c i))
      rw [h0, minpoly.aeval, map_zero]
    let orb := Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => act σ W0)
    let emb : orb → tupSet := fun w => ⟨fun i => w.2.choose (c i), hmem_tup _⟩
    have hemb_inj : Function.Injective emb := by
      intro w1 w2 heq
      have hcoords : ∀ i : Fin m, w1.2.choose (c i) = w2.2.choose (c i) :=
        fun i => congrFun (congrArg Subtype.val heq) i
      have hact := (hAct_eq_iff w1.2.choose w2.2.choose).mpr hcoords
      apply Subtype.ext
      have h1 : act w1.2.choose W0 = w1.1 := w1.2.choose_spec
      have h2 : act w2.2.choose W0 = w2.1 := w2.2.choose_spec
      rw [← h1, ← h2, hact]
    have : Finite tupSet := htup_fin.to_subtype
    have : Finite orb := Finite.of_injective emb hemb_inj
    exact Set.toFinite _
  refine ⟨hAlg, hFin, ?_⟩
  intro z hFix
  have hz_count : (Set.range (fun σ : ℂ ≃ₐ[k0] ℂ => σ z)).Countable := by
    refine (Set.countable_singleton z).mono ?_
    rintro _ ⟨σ, rfl⟩
    exact hFix σ
  have hz_alg : IsAlgebraic k0 z := countable_orbit_implies_algebraic_proof k0 z hz_count
  have hz_int : IsIntegral k0 z := hz_alg.isIntegral
  set p : Polynomial k0 := minpoly k0 z
  have hp_irred : Irreducible p := minpoly.irreducible hz_int
  have hp_monic : p.Monic := minpoly.monic hz_int
  have hp_deg_pos : 0 < p.natDegree := minpoly.natDegree_pos hz_int
  by_cases hdeg1 : p.natDegree = 1
  · have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
      have h1 := Polynomial.eq_X_add_C_of_degree_eq_one
        (by rw [Polynomial.degree_eq_natDegree hp_monic.ne_zero, hdeg1]; rfl)
      have hlead : p.leadingCoeff = 1 := hp_monic.leadingCoeff
      rw [hlead, map_one, one_mul] at h1
      exact h1
    have heval : Polynomial.aeval z p = 0 := minpoly.aeval k0 z
    rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at heval
    have hz_eq : z = (-(p.coeff 0) : k0) := by
      have : z + (p.coeff 0 : ℂ) = 0 := heval
      simpa using eq_neg_of_add_eq_zero_left this
    rw [hz_eq]
    exact (-(p.coeff 0)).2
  · exfalso
    have hp_deg_ge2 : 2 ≤ p.natDegree := by omega
    have hp_sep : p.Separable := hp_irred.separable
    have hpmap_sep : (p.map (algebraMap k0 ℂ)).Separable := hp_sep.map
    have hpmap_ne : p.map (algebraMap k0 ℂ) ≠ 0 := Polynomial.map_ne_zero hp_monic.ne_zero
    have hnodup : (p.map (algebraMap k0 ℂ)).roots.Nodup :=
      Polynomial.nodup_roots hpmap_sep
    have hsplits : (p.map (algebraMap k0 ℂ)).Splits := IsAlgClosed.splits _
    have hcard : (p.map (algebraMap k0 ℂ)).roots.card = p.natDegree := by
      have h1 := Polynomial.Splits.natDegree_eq_card_roots hsplits
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap k0 ℂ).injective] at h1
      exact h1.symm
    have hz_mem : z ∈ (p.map (algebraMap k0 ℂ)).roots := by
      rw [Polynomial.mem_roots hpmap_ne, Polynomial.IsRoot.def, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      exact minpoly.aeval k0 z
    have hcard_erase : 0 < ((p.map (algebraMap k0 ℂ)).roots.erase z).card := by
      rw [Multiset.card_erase_of_mem hz_mem, hcard, Nat.pred_eq_sub_one]
      omega
    rcases Multiset.card_pos_iff_exists_mem.mp hcard_erase with ⟨z', hz'_erase⟩
    have hz'_ne : z' ≠ z := by
      intro heq
      rw [heq] at hz'_erase
      have h1 : 1 ≤ Multiset.count z ((p.map (algebraMap k0 ℂ)).roots.erase z) :=
        Multiset.count_pos.mpr hz'_erase
      rw [Multiset.count_erase_self] at h1
      have hle : Multiset.count z (p.map (algebraMap k0 ℂ)).roots ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup z
      omega
    have hz'_mem : z' ∈ (p.map (algebraMap k0 ℂ)).roots := Multiset.mem_of_mem_erase hz'_erase
    have hz'_eval : Polynomial.aeval z' p = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hpmap_ne).mp hz'_mem
    have hz'_int : IsIntegral k0 z' := ⟨p, hp_monic, hz'_eval⟩
    have hmp' : minpoly k0 z' = p :=
      (minpoly.eq_of_irreducible_of_monic hp_irred hz'_eval hp_monic).symm
    let pb1 := IntermediateField.adjoin.powerBasis hz_int
    let pb2 := IntermediateField.adjoin.powerBasis hz'_int
    have hpb_mp : minpoly k0 pb1.gen = minpoly k0 pb2.gen := by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.adjoin.powerBasis_gen]
      have h1 : minpoly k0 (IntermediateField.AdjoinSimple.gen k0 z) = minpoly k0 z := by
        have h := minpoly.algHom_eq (IntermediateField.val k0⟮z⟯)
          (IntermediateField.val k0⟮z⟯).injective (IntermediateField.AdjoinSimple.gen k0 z)
        simpa using h.symm
      have h2 : minpoly k0 (IntermediateField.AdjoinSimple.gen k0 z') = minpoly k0 z' := by
        have h := minpoly.algHom_eq (IntermediateField.val k0⟮z'⟯)
          (IntermediateField.val k0⟮z'⟯).injective (IntermediateField.AdjoinSimple.gen k0 z')
        simpa using h.symm
      rw [h1, h2, hmp']
    let e0 : k0⟮z⟯ ≃ₐ[k0] k0⟮z'⟯ := pb1.equivOfMinpoly pb2 hpb_mp
    have he0_gen : (e0 ⟨z, IntermediateField.mem_adjoin_simple_self k0 z⟩ : ℂ) = z' := by
      have h := pb1.equivOfMinpoly_gen pb2 hpb_mp
      exact congrArg Subtype.val h
    rcases extend_intermediateField_equiv k0
        (IntermediateField.isAlgebraic_adjoin_simple hz_int)
        (IntermediateField.isAlgebraic_adjoin_simple hz'_int) e0 with ⟨σ, hσ⟩
    have hσz : σ z = z' := by
      calc
        σ z = σ (⟨z, IntermediateField.mem_adjoin_simple_self k0 z⟩ : k0⟮z⟯) := rfl
        _ = (e0 ⟨z, IntermediateField.mem_adjoin_simple_self k0 z⟩ : ℂ) := hσ _
        _ = z' := he0_gen
    exact hz'_ne (hσz.symm.trans (hFix σ))

theorem mumford_tate_stabilizer_conjugation_proof
    {GBC GBCsig GdR Gdsig GB2 GB2sig Get2 Gsiget2 : Type*}
    {TBQ TBQsig TBC TBCsig TdR Tdsig TB2 TB2sig Tet2 Tsiget2 : Type*}
    [Group GBC] [Group GBCsig] [Group GdR] [Group Gdsig]
    [Group GB2] [Group GB2sig] [Group Get2] [Group Gsiget2]
    [MulAction GBC TBC] [MulAction GBCsig TBCsig]
    [MulAction GdR TdR] [MulAction Gdsig Tdsig]
    [MulAction GB2 TB2] [MulAction GB2sig TB2sig]
    [MulAction Get2 Tet2] [MulAction Gsiget2 Tsiget2]
    (cG : GBC ≃* GdR) (cGsig : GBCsig ≃* Gdsig)
    (compG : GB2 ≃* Get2) (compGsig : GB2sig ≃* Gsiget2)
    (σGdR : GdR ≃* Gdsig) (σGet2 : Get2 ≃* Gsiget2)
    (ιC : TBQ → TBC) (ιCsig : TBQsig → TBCsig)
    (ι2 : TBQ → TB2) (ι2sig : TBQsig → TB2sig)
    (cT : TBC ≃ TdR) (cTsig : TBCsig ≃ Tdsig)
    (compT : TB2 ≃ Tet2) (compTsig : TB2sig ≃ Tsiget2)
    (σTdR : TdR ≃ Tdsig) (σTet2 : Tet2 ≃ Tsiget2)
    (hc : ∀ g t, cG g • cT t = cT (g • t))
    (hcsig : ∀ g t, cGsig g • cTsig t = cTsig (g • t))
    (hcomp : ∀ g t, compG g • compT t = compT (g • t))
    (hcompsig : ∀ g t, compGsig g • compTsig t = compTsig (g • t))
    (hσdR : ∀ g t, σGdR g • σTdR t = σTdR (g • t))
    (hσet2 : ∀ g t, σGet2 g • σTet2 t = σTet2 (g • t))
    (S1 : Set TBQ) (S2 : Set TBQsig) (Φ : TBQ → TBQsig)
    (hΦ_bij : Set.BijOn Φ S1 S2)
    (hΦ_dR : ∀ t ∈ S1, σTdR (cT (ιC t)) = cTsig (ιCsig (Φ t)))
    (hΦ_et2 : ∀ t ∈ S1, σTet2 (compT (ι2 t)) = compTsig (ι2sig (Φ t))) :
    let MT1_C : Subgroup GBC := tensorStabilizer (ιC '' S1)
    let MT2_C : Subgroup GBCsig := tensorStabilizer (ιCsig '' S2)
    let MT1_2 : Subgroup GB2 := tensorStabilizer (ι2 '' S1)
    let MT2_2 : Subgroup GB2sig := tensorStabilizer (ι2sig '' S2)
    let MT1dR : Subgroup GdR := MT1_C.map cG.toMonoidHom
    let MT2dR : Subgroup Gdsig := MT2_C.map cGsig.toMonoidHom
    let MT1et2 : Subgroup Get2 := MT1_2.map compG.toMonoidHom
    let MT2et2 : Subgroup Gsiget2 := MT2_2.map compGsig.toMonoidHom
    MT1dR.map σGdR.toMonoidHom = MT2dR ∧
    MT1et2.map σGet2.toMonoidHom = MT2et2 ∧
    Nonempty (MT1_C ≃* MT2_C) ∧
    Nonempty (MT1_2 ≃* MT2_2) ∧
    Nonempty (MT1et2 ≃* MT2et2) := by
  intro MT1_C MT2_C MT1_2 MT2_2 MT1dR MT2dR MT1et2 MT2et2
  have hMT1dR : MT1dR = tensorStabilizer (cT '' (ιC '' S1)) :=
    stabilizer_map_eq cG cT hc (ιC '' S1)
  have hMT2dR : MT2dR = tensorStabilizer (cTsig '' (ιCsig '' S2)) :=
    stabilizer_map_eq cGsig cTsig hcsig (ιCsig '' S2)
  have hMT1et2 : MT1et2 = tensorStabilizer (compT '' (ι2 '' S1)) :=
    stabilizer_map_eq compG compT hcomp (ι2 '' S1)
  have hMT2et2 : MT2et2 = tensorStabilizer (compTsig '' (ι2sig '' S2)) :=
    stabilizer_map_eq compGsig compTsig hcompsig (ι2sig '' S2)
  have himg_dR : σTdR '' (cT '' (ιC '' S1)) = cTsig '' (ιCsig '' S2) := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨ιCsig (Φ t), ⟨Φ t, hΦ_bij.mapsTo ht, rfl⟩, (hΦ_dR t ht).symm⟩
    · rintro ⟨_, ⟨t2, ht2, rfl⟩, rfl⟩
      rcases hΦ_bij.surjOn ht2 with ⟨t1, ht1, rfl⟩
      exact ⟨cT (ιC t1), ⟨ιC t1, ⟨t1, ht1, rfl⟩, rfl⟩, hΦ_dR t1 ht1⟩
  have himg_et2 : σTet2 '' (compT '' (ι2 '' S1)) = compTsig '' (ι2sig '' S2) := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
      exact ⟨ι2sig (Φ t), ⟨Φ t, hΦ_bij.mapsTo ht, rfl⟩, (hΦ_et2 t ht).symm⟩
    · rintro ⟨_, ⟨t2, ht2, rfl⟩, rfl⟩
      rcases hΦ_bij.surjOn ht2 with ⟨t1, ht1, rfl⟩
      exact ⟨compT (ι2 t1), ⟨ι2 t1, ⟨t1, ht1, rfl⟩, rfl⟩, hΦ_et2 t1 ht1⟩
  have hdR_eq : MT1dR.map σGdR.toMonoidHom = MT2dR := by
    rw [hMT1dR, hMT2dR, stabilizer_map_eq σGdR σTdR hσdR, himg_dR]
  have het2_eq : MT1et2.map σGet2.toMonoidHom = MT2et2 := by
    rw [hMT1et2, hMT2et2, stabilizer_map_eq σGet2 σTet2 hσet2, himg_et2]
  refine ⟨hdR_eq, het2_eq, ?_, ?_, ?_⟩
  · let e1 : MT1_C ≃* MT1dR := cG.subgroupMap MT1_C
    let e2 : MT1dR ≃* MT1dR.map σGdR.toMonoidHom := σGdR.subgroupMap MT1dR
    let e3 : MT1dR.map σGdR.toMonoidHom ≃* MT2dR := MulEquiv.subgroupCongr hdR_eq
    let e4 : MT2_C ≃* MT2dR := cGsig.subgroupMap MT2_C
    exact ⟨((e1.trans e2).trans e3).trans e4.symm⟩
  · let e1 : MT1_2 ≃* MT1et2 := compG.subgroupMap MT1_2
    let e2 : MT1et2 ≃* MT1et2.map σGet2.toMonoidHom := σGet2.subgroupMap MT1et2
    let e3 : MT1et2.map σGet2.toMonoidHom ≃* MT2et2 := MulEquiv.subgroupCongr het2_eq
    let e4 : MT2_2 ≃* MT2et2 := compGsig.subgroupMap MT2_2
    exact ⟨((e1.trans e2).trans e3).trans e4.symm⟩
  · let e2 : MT1et2 ≃* MT1et2.map σGet2.toMonoidHom := σGet2.subgroupMap MT1et2
    let e3 : MT1et2.map σGet2.toMonoidHom ≃* MT2et2 := MulEquiv.subgroupCongr het2_eq
    exact ⟨e2.trans e3⟩

theorem block_diagonal_mt_factor_projection_proof
    {ι : Type*} {G1 G2 : ι → Type*} [∀ j, Group (G1 j)] [∀ j, Group (G2 j)]
    (σ : ∀ j, G1 j ≃* G2 j)
    (H1 : Subgroup (∀ j, G1 j)) (H2 : Subgroup (∀ j, G2 j))
    (hConj : H1.map (MulEquiv.piCongrRight σ).toMonoidHom = H2) (j : ι) :
    (H1.map (Pi.evalMonoidHom G1 j)).map (σ j).toMonoidHom =
      H2.map (Pi.evalMonoidHom G2 j) := by
  ext y
  rw [← hConj]
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Pi.evalMonoidHom_apply]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨fun i => σ i (g i), ⟨g, hg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g j, ⟨g, hg, rfl⟩, rfl⟩

end AbsoluteHodge.Proofs.Section5LociMT
end
