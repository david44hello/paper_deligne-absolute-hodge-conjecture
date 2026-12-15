/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Data.ZMod.Defs

/-! # Core Mathematical Definitions for Deligne's Absolute Hodge Conjecture

Shared pure-Mathlib definitions imported by both the solution modules in `lean/` and the
independent comparison target `comparator/Challenge.lean`. -/

@[expose] public section
noncomputable section

namespace AbsoluteHodge

open Matrix Finset Polynomial
open scoped Classical

/-- Active-flag jump height `h(F|_L)` of a single-step line filtration `P^1 = k · (u, 1)`
restricted to the rational graph line `L = k · (x, 1)` inside `V × k`: equals `1` if
`(x, 1) ∈ k · (u, 1)` and `0` otherwise (Section 5.1, Theorem 5.2 Step 3). -/
def activeFlagGraphHeight (k : Type*) {V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (x u : V) : ℝ :=
  if ((x, (1 : k)) : V × k) ∈ Submodule.span k {((u, (1 : k)) : V × k)} then 1 else 0

/-! ## Section 2 & 3: Wire Size, Shear Matrix & Height Budget -/

/-- Exact wire flag measurement size formula of eq. (3.2) (`[Z, (11.4)]`):
`size L(Λ; F, G) = 2 (b n_Λ - covolLog + η h(F) + (1 - η) h(G))`. -/
def wireFlagSize (b nLam covolLog eta hF hG : ℝ) : ℝ :=
  2 * (b * nLam - covolLog + eta * hF + (1 - eta) * hG)

/-- Full hot entropy `s(A_1) = 2 (b - a)` of a rank-1 complex wire on digit band `[a, b]`. -/
def unitWireHotSize (a b : ℝ) : ℝ :=
  2 * (b - a)

/-- `2 × 2` shear matrix `Ψ(α) = !![1, 0; α, 1]` mapping the first coordinate line onto the
graph `{(x, α x)}` (Section 4, Theorem 4.1 Step 3). -/
def shearMatrix {R : Type*} [Ring R] (α : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; α, 1]

/-- Inverse `2 × 2` shear matrix `Ψ(α)⁻¹ = !![1, 0; -α, 1]`. -/
def shearMatrixInv {R : Type*} [Ring R] (α : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; -α, 1]

/-- Graph subgroup `H(α) = {(x, α x) | x ∈ R}` inside `R × R`. -/
def graphSubmodule (R : Type*) [CommRing R] (α : R) : Submodule R (R × R) where
  carrier := {p | p.2 = α * p.1}
  add_mem' := by
    intro a b ha hb
    change a.2 + b.2 = α * (a.1 + b.1)
    rw [ha, hb, mul_add]
  zero_mem' := by
    change (0 : R) = α * 0
    rw [mul_zero]
  smul_mem' := by
    intro c a ha
    change c * a.2 = α * (c * a.1)
    rw [ha, mul_left_comm]

/-- Weak/Hard Lefschetz `2 × 2` intersection matrix on `H^d(ℙ^d × ℙ^1)` (Section 3.2). -/
def seedIntersectionMatrix (a D : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![a, D; D, 0]

/-! ## Section 4 & 5: Dyadic Rationality, Odd-Denominator Saturation & Tannakian Stabilizers -/

/-- A `2`-adic number `x : ℚ_[2]` is rational if it lies in the image of `ℚ ↪ ℚ_[2]`. -/
def IsRationalPadic (x : ℚ_[2]) : Prop :=
  x ∈ Set.range (algebraMap ℚ ℚ_[2])

/-- A vector `w : Fin m → ℚ_[2]` is rational if every coordinate lies in `ℚ ↪ ℚ_[2]`. -/
def IsRationalPadicVec {m : ℕ} (w : Fin m → ℚ_[2]) : Prop :=
  ∀ r : Fin m, IsRationalPadic (w r)

/-- Simultaneous pointwise stabilizer subgroup of a subset `S` under a group action of `G` on `T`. -/
def tensorStabilizer {G T : Type*} [Group G] [MulAction G T] (S : Set T) : Subgroup G where
  carrier := {g | ∀ t ∈ S, g • t = t}
  mul_mem' := by
    intro a b ha hb t ht
    rw [mul_smul, hb t ht, ha t ht]
  one_mem' := by
    intro t _
    exact one_smul G t
  inv_mem' := by
    intro a ha t ht
    calc a⁻¹ • t = a⁻¹ • (a • t) := by rw [ha t ht]
      _ = t := inv_smul_smul a t

/-- Abstract decreasing integer filtration on a `k`-module `V`. -/
structure DecFiltration (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  step : ℤ → Submodule k V
  antitone : ∀ {i j : ℤ}, i ≤ j → step j ≤ step i

/-- Griffiths transversality of a derivation `D : V →ₗ[k] V` on a decreasing filtration `P`:
`D (P^j) ⊆ P^{j - 1}` for every `j : ℤ`. -/
def IsGriffithsTransverse {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (D : V →ₗ[k] V) (P : DecFiltration k V) : Prop :=
  ∀ j : ℤ, ∀ v ∈ P.step j, D v ∈ P.step (j - 1)

/-- Formal `r`-fold commutator `ad_s^r(T)` of an additive endomorphism `T` of `k[X]` with
multiplication by the indeterminate `X` (Appendix A.4). -/
def iterCommX {k : Type*} [CommRing k] :
    ℕ → (Polynomial k →ₗ[k] Polynomial k) → (Polynomial k →ₗ[k] Polynomial k)
  | 0, T => T
  | r + 1, T =>
      let M : Polynomial k →ₗ[k] Polynomial k := LinearMap.mulLeft k Polynomial.X
      let prev := iterCommX r T
      prev.comp M - M.comp prev

/-- The `r`-th formal derivative operator `∂_s^r` on `k[X]` as a `k`-linear map. -/
def iterDerivLin {k : Type*} [CommRing k] :
    ℕ → (Polynomial k →ₗ[k] Polynomial k)
  | 0 => LinearMap.id
  | r + 1 => Polynomial.derivative.comp (iterDerivLin r)

/-- Maximal irreducible closed subsets of a subset `HL` within an abstract family `IsIrredClosed`
(Section 5.4, Theorem 1.3 Step 1). -/
def IsMaxIrredComponent {X : Type*} (IsIrredClosed : Set X → Prop) (HL W : Set X) : Prop :=
  IsIrredClosed W ∧ W ⊆ HL ∧ ∀ W' : Set X, IsIrredClosed W' → W' ⊆ HL → W ⊆ W' → W' = W

/-- Single-jump filtration jumping from `⊤` to `⊥` at index `j0` (Appendix A.3–A.4). -/
def singleJumpFiltration (k V : Type*) [Field k] [AddCommGroup V] [Module k V] (j0 : ℤ) :
    DecFiltration k V where
  step := fun j => if j ≤ j0 then ⊤ else ⊥
  antitone := by
    intro i j hij
    by_cases h1 : j ≤ j0
    · have h2 : i ≤ j0 := le_trans hij h1
      simp [h1, h2]
    · simp [h1]

/-- Kummer square map on relative homology coordinates `(e, l) ↦ 2 • l` (Appendix A.2). -/
def kummerSqMap (k : Type*) [Field k] : (k × k) →ₗ[k] k where
  toFun := fun p => (2 : k) * p.2
  map_add' := fun _ _ => mul_add _ _ _
  map_smul' := fun c p => by
    simp only [Prod.smul_snd, smul_eq_mul, RingHom.id_apply, mul_left_comm]

/-- Inclusion of the loop line `l ↦ (0, l)` in Kummer relative homology (Appendix A.2). -/
def kummerLoopIncl (k : Type*) [Field k] : k →ₗ[k] (k × k) where
  toFun := fun l => (0, l)
  map_add' := fun _ _ => by simp
  map_smul' := fun _ _ => by simp

/-- Complex conjugation as a ring automorphism `c_∞ ∈ Aut(ℂ)`. -/
def complexConjEquiv : ℂ ≃+* ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := star_involutive
  right_inv := star_involutive
  map_mul' := map_mul (starRingEnd ℂ)
  map_add' := map_add (starRingEnd ℂ)

end AbsoluteHodge
end
