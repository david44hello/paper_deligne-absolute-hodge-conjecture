/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A sharp sampling threshold for dyadic rationality

The single comparison treats the integer relations in Step 3 of Theorem 4.1 on
the even indices and extends them to sparse scales. The geometric construction
of the relations and the Absolute Hodge Conjecture are outside this comparison.
-/

@[expose] public section

namespace DyadicSampling

/-- The short relation at scale `N`, with strict height and dyadic precision. -/
def Passes (x : ℤ_[2]) (N : ℕ) : Prop :=
  ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ |a| < 2 ^ (3 * N) ∧ |b| < 2 ^ (3 * N) ∧
    (2 : ℤ_[2]) ^ (10 * N) ∣ (a : ℤ_[2]) + (b : ℤ_[2]) * x

variable {x : ℤ_[2]} {n m : ℕ} {a b c d : ℤ}

/-- A particular short pair, before quantifying over its two coefficients. -/
def Short (x : ℤ_[2]) (n : ℕ) (a b : ℤ) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ |a| < 2 ^ (3 * n) ∧ |b| < 2 ^ (3 * n) ∧
    (2 : ℤ_[2]) ^ (10 * n) ∣ (a : ℤ_[2]) + (b : ℤ_[2]) * x

lemma small_zero {z : ℤ} {e : ℕ} (hd : (2 : ℤ_[2]) ^ e ∣ (z : ℤ_[2]))
    (hs : |z| < 2 ^ e) : z = 0 := by
  have hz : (2 : ℤ) ^ e ∣ z := by
    simpa using (PadicInt.pow_p_dvd_int_iff (p := 2) e z).mp (by simpa using hd)
  by_contra h
  exact hs.not_ge (Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr hz))

lemma Short.nonzero (h : Short x n a b) : b ≠ 0 := by
  rintro rfl
  have hz := small_zero (z := a) (e := 10 * n) (by simpa using h.2.2.2)
    (h.2.1.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))
  exact h.1.elim (· hz) (· rfl)

/-- Both short forms imply divisibility of the determinant at the smaller scale. -/
lemma Short.det (h : Short x n a b) (h' : Short x m c d) (hnm : n ≤ m)
    (hgap : 3 * m < 7 * n) : a * d = c * b := by
  have hd := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (Nat.mul_le_mul_left 10 hnm)) h'.2.2.2
  apply sub_eq_zero.mp
  apply small_zero (e := 10 * n)
  · rw [show ((a * d - c * b : ℤ) : ℤ_[2]) =
        d * ((a : ℤ_[2]) + b * x) - b * ((c : ℤ_[2]) + d * x) by push_cast; ring]
    exact dvd_sub (dvd_mul_of_dvd_right h.2.2.2 _) (dvd_mul_of_dvd_right hd _)
  · calc
      _ ≤ |a * d| + |c * b| := abs_sub _ _
      _ < 2 ^ (3 * n) * 2 ^ (3 * m) + 2 ^ (3 * m) * 2 ^ (3 * n) := by
        rw [abs_mul, abs_mul]
        exact add_lt_add (mul_lt_mul'' h.2.1 h'.2.2.1 (abs_nonneg _) (abs_nonneg _))
          (mul_lt_mul'' h'.2.1 h.2.2.1 (abs_nonneg _) (abs_nonneg _))
      _ = 2 ^ (3 * n + 3 * m + 1) := by rw [pow_succ, pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

lemma valuation_dvd (z : ℤ_[2]) (hz : z ≠ 0) (e : ℕ) :
    (2 : ℤ_[2]) ^ e ∣ z ↔ e ≤ z.valuation := by
  simpa [Ideal.mem_span_singleton] using PadicInt.mem_span_pow_iff_le_valuation z hz e

/-- Collinearity with a short pair forces high precision on any fixed form. -/
lemma Short.precision (h : Short x n c d) (he : a * d = c * b)
    (hnz : (a : ℤ_[2]) + b * x ≠ 0) :
    7 * n < ((a : ℤ_[2]) + b * x).valuation := by
  have hd : (d : ℤ_[2]) ≠ 0 := Int.cast_ne_zero.mpr h.nonzero
  have hv : (d : ℤ_[2]).valuation < 3 * n := by
    by_contra! hle
    exact h.nonzero (small_zero ((valuation_dvd d hd _).mpr hle) h.2.2.1)
  have he' : (a : ℤ_[2]) * d = c * (b : ℤ_[2]) := by exact_mod_cast he
  have hu : (2 : ℤ_[2]) ^ (10 * n) ∣ (d : ℤ_[2]) * (a + b * x) := by
    rw [show (d : ℤ_[2]) * (a + b * x) = b * (c + d * x) by linear_combination he']
    exact dvd_mul_of_dvd_right h.2.2.2 _
  have hv' := (valuation_dvd _ (mul_ne_zero hd hnz) _).mp hu
  rw [PadicInt.valuation_mul hd hnz] at hv'
  omega

lemma rational_pair (hx : ∃ q : ℚ, (x : ℚ_[2]) = q) :
    ∃ a b : ℤ, b ≠ 0 ∧ (a : ℤ_[2]) + b * x = 0 := by
  obtain ⟨q, hq⟩ := hx
  refine ⟨-q.num, q.den, Int.ofNat_ne_zero.mpr q.den_ne_zero, ?_⟩
  apply PadicInt.coe_inj.mp
  have he : (q : ℚ_[2]) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  push_cast
  rw [hq, mul_comm, he, neg_add_cancel]

lemma rational_of_pair (hb : b ≠ 0) (he : (a : ℤ_[2]) + b * x = 0) :
    ∃ q : ℚ, (x : ℚ_[2]) = q := by
  refine ⟨-(a : ℚ) / b, ?_⟩
  have hv := PadicInt.coe_inj.mpr he
  push_cast at hv ⊢
  apply eq_div_of_mul_eq (Int.cast_ne_zero.mpr hb)
  linear_combination hv

lemma rational_short {N : ℕ → ℕ} (hN : StrictMono N)
    (hx : ∃ q : ℚ, (x : ℚ_[2]) = q) :
    ∃ a b : ℤ, b ≠ 0 ∧ ∃ k, ∀ i ≥ k, Short x (N i) a b := by
  obtain ⟨a, b, hb, he⟩ := rational_pair hx
  refine ⟨a, b, hb, a.natAbs + b.natAbs, ?_⟩
  intro i hi
  have hle : i ≤ N i := hN.id_le i
  have hlt : i < (2 : ℕ) ^ (3 * N i) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hcast : (i : ℤ) < 2 ^ (3 * N i) := by exact_mod_cast hlt
  exact ⟨.inr hb, abs_lt.mpr (by omega), abs_lt.mpr (by omega), by rw [he]; exact dvd_zero _⟩

lemma subcritical {N : ℕ → ℕ} (hN : StrictMono N)
    (hg : ∃ k, ∀ i ≥ k, 3 * N (i + 1) < 7 * N i)
    (hp : ∃ k, ∀ i ≥ k, ∃ a b : ℤ, Short x (N i) a b) :
    ∃ q : ℚ, (x : ℚ_[2]) = q := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := hp
  let k := max u v
  have hh : ∀ i, ∃ a b : ℤ, Short x (N (k + i)) a b := fun i => hv _ (by unfold k; omega)
  choose a b h using hh
  have hprop (i : ℕ) : a 0 * b i = a i * b 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hr := (h i).det (h (i + 1)) (hN.monotone (by omega))
        (hu (k + i) (by unfold k; omega))
      apply mul_left_cancel₀ (h i).nonzero
      linear_combination b (i + 1) * ih + b 0 * hr
  apply rational_of_pair (a := a 0) (h 0).nonzero
  by_contra hne
  let t := ((a 0 : ℤ_[2]) + b 0 * x).valuation
  have hl : 7 * N (k + t) < t := (h t).precision (hprop t) hne
  have hle : k + t ≤ N (k + t) := hN.id_le _
  omega

lemma irrational_of_changing {N : ℕ → ℕ} (hN : StrictMono N) (hstart : 2 ≤ N 0)
    {A B : ℕ → ℤ} (h : ∀ i, Short x (N i) (A i) (B i))
    (hd : ∀ i, A i * B (i+1) ≠ A (i+1) * B i) :
    ¬ ∃ q : ℚ, (x : ℚ_[2]) = q := by
  intro hx
  obtain ⟨a, b, hb, k, hk⟩ := rational_short hN hx
  have he (i : ℕ) (hi : k ≤ i) : A i * b = a * B i := by
    have hn := hN.monotone (Nat.zero_le i)
    exact (h i).det (hk i hi) le_rfl (by omega)
  apply hd k
  apply mul_left_cancel₀ hb
  linear_combination B (k+1) * he k le_rfl - B k * he (k+1) (by omega)

/-- A primitive slope with positive odd denominator in the top quarter. -/
structure Slope (n : ℕ) where
  a : ℤ
  b : ℤ
  pos : 0 < b
  low : 3 * 2 ^ (3 * n) ≤ 4 * b
  high : b < 2 ^ (3 * n)
  bound : |a| ≤ b
  odd : Odd b
  reduced : IsCoprime a b

/-- The two eighths of the top quarter encode a Boolean. -/
def Code (n : ℕ) (b : ℤ) (bit : Bool) : Prop :=
  (bit = true ↔ 7 * 2 ^ (3 * n) ≤ 8 * b)

lemma first_slope (hn : 2 ≤ n) : Nonempty (Slope n) := by
  have hpow : (2 : ℤ) ^ 2 ≤ 2 ^ (3 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at hpow
  refine ⟨⟨1, 2 ^ (3 * n) - 1, by omega, by omega, by omega,
    by rw [abs_one]; omega, ?_, isCoprime_one_left⟩⟩
  refine ⟨2 ^ (3 * n - 1) - 1, ?_⟩
  conv_lhs => rw [show 3 * n = 3 * n - 1 + 1 by omega, pow_succ]
  ring

lemma odd_coprime (h : Odd b) : IsCoprime 2 b := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨-t, 1, by ring⟩

/-- An odd representative of a prescribed residue lies within two moduli. -/
lemma odd_residue (hb : 0 < b) (ho : Odd b) (t l : ℤ) :
    ∃ d k : ℤ, d = t + b * k ∧ Odd d ∧ l ≤ d ∧ d < l + 2 * b := by
  let r := (t - l) % b
  let q := (t - l) / b
  have hr : 0 ≤ r := Int.emod_nonneg _ hb.ne'
  have hu : r < b := Int.emod_lt_of_pos _ hb
  have he : r + b * q = t - l := Int.emod_add_mul_ediv _ _
  by_cases h : Odd (l + r)
  · exact ⟨l + r, -q, by rw [mul_neg]; omega, h, by omega, by omega⟩
  · rw [Int.odd_iff] at ho h
    refine ⟨l + r + b, 1 - q, ?_, Int.odd_iff.mpr (by omega), by omega, by omega⟩
    rw [mul_sub, mul_one]
    omega

lemma coded_denominator (u : Slope n) (hn : 2 ≤ n) (hg : 7 * n < 3 * m)
    (t : ℤ) (bit : Bool) :
    ∃ d k : ℤ, d = t + u.b * k ∧ Odd d ∧ 3 * 2 ^ (3 * m) ≤ 4 * d ∧
      d < 2 ^ (3 * m) ∧ Code m d bit := by
  let e : ℤ := 2 ^ (3 * m - 3)
  have hwidth : 2 * u.b ≤ e := by
    have he : (2 : ℤ) ^ (3 * n + 1) ≤ e := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at he
    have := u.high
    omega
  have htop : (2 : ℤ) ^ (3 * m) = e * 8 := by
    unfold e
    rw [show 3 * m = 3 * m - 3 + 3 by omega, pow_add]
    simp [show 3 ≤ 3 * m by omega]
  obtain ⟨d, k, heq, ho, hl, hr⟩ :=
    odd_residue u.pos u.odd t (if bit then 7 * e else 6 * e)
  refine ⟨d, k, heq, ho, ?_⟩
  unfold Code
  cases bit <;> simp at hl hr ⊢ <;> omega

lemma product_large (u : Slope n) (hd : 3 * 2 ^ (3 * m) ≤ 4 * d)
    (hg : 7 * n < 3 * m) : 2 ^ (10 * n) < u.b * d := by
  have hp := mul_le_mul u.low hd (by positivity) (by have := u.pos; positivity)
  have he : (2 : ℤ) ^ (10 * n + 1) ≤ 2 ^ (3 * n + 3 * m) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ, pow_add] at he
  linarith [show (0 : ℤ) < 2 ^ (10 * n) by positivity]

/-- Use the sign of the old numerator to control the new slope. -/
def stepSize (u : Slope n) : ℤ :=
  if 0 ≤ u.a then 2 ^ (10 * n) else -(2 ^ (10 * n))

lemma step_nonzero (u : Slope n) : stepSize u ≠ 0 := by
  unfold stepSize
  split <;> simp

lemma step_reduced (u : Slope n) (ho : Odd d)
    (he : u.a * d - c * u.b = stepSize u) : IsCoprime c d := by
  have hp : IsCoprime ((2 : ℤ) ^ (10 * n)) d := (odd_coprime ho).pow_left
  have hs : IsCoprime (-(stepSize u)) d := by
    unfold stepSize
    split
    · exact hp.neg_left
    · rw [neg_neg]; exact hp
  rw [← he, show -(u.a * d - c * u.b) = c * u.b + d * (-u.a) by ring] at hs
  exact hs.of_add_mul_left_left.of_mul_left_left

lemma step_bound (u : Slope n) (hd : 0 < d) (hp : 2 ^ (10 * n) < u.b * d)
    (he : u.a * d - c * u.b = stepSize u) : |c| ≤ d := by
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp u.bound).1 hd.le
  have hh := mul_le_mul_of_nonneg_right (abs_le.mp u.bound).2 hd.le
  apply (mul_le_mul_iff_left₀ u.pos).mp
  rw [← abs_of_pos u.pos, ← abs_mul, abs_of_pos u.pos, abs_le]
  have hpow : 0 < (2 : ℤ) ^ (10 * n) := by positivity
  unfold stepSize at he
  split at he
  · have hz := mul_nonneg (show 0 ≤ u.a by assumption) hd.le
    constructor <;> linarith
  · have hz := mul_nonpos_of_nonpos_of_nonneg (show u.a ≤ 0 by omega) hd.le
    constructor <;> linarith

lemma next_slope (u : Slope n) (hn : 2 ≤ n) (hg : 7 * n < 3 * m) (bit : Bool) :
    ∃ v : Slope m, u.a * v.b - v.a * u.b = stepSize u ∧ Code m v.b bit := by
  obtain ⟨s, r, hsr⟩ := u.reduced
  obtain ⟨d, k, hd, ho, hl, hh, hcode⟩ := coded_denominator u hn hg (s * stepSize u) bit
  let c := u.a * k - r * stepSize u
  have he : u.a * d - c * u.b = stepSize u := by
    rw [hd]
    unfold c
    linear_combination stepSize u * hsr
  have hpos : 0 < d := by
    have : 0 < (2 : ℤ) ^ (3 * m) := by positivity
    omega
  exact ⟨⟨c, d, hpos, hl, hh, step_bound u hpos (product_large u hl hg) he,
    ho, step_reduced u ho he⟩, he, hcode⟩

/-- All dyadic integers satisfying the residue condition of this slope. -/
def cell (u : Slope n) : Set ℤ_[2] :=
  {x | (2 : ℤ_[2]) ^ (10 * n) ∣ (u.a : ℤ_[2]) + u.b * x}

lemma Slope.unit (u : Slope n) : IsUnit (u.b : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_intCast_eq_one_iff]
  simpa using (odd_coprime u.odd).symm

lemma cell_nonempty (u : Slope n) : (cell u).Nonempty := by
  obtain ⟨x, hx⟩ : (u.b : ℤ_[2]) ∣ -(u.a : ℤ_[2]) := u.unit.dvd
  refine ⟨x, ?_⟩
  change (2 : ℤ_[2]) ^ (10*n) ∣ (u.a : ℤ_[2]) + u.b * x
  rw [← hx, add_neg_cancel]
  exact dvd_zero _

lemma cell_closed (u : Slope n) : IsClosed (cell u) := by
  have he : cell u = {x : ℤ_[2] | ‖(u.a : ℤ_[2]) + u.b * x‖ ≤
      ((2 : ℕ) : ℝ) ^ (-((10 * n : ℕ) : ℤ))} := by
    ext x
    simpa [cell, Ideal.mem_span_singleton] using
      (PadicInt.norm_le_pow_iff_mem_span_pow ((u.a : ℤ_[2]) + (u.b : ℤ_[2]) * x) (10 * n)).symm
  rw [he]
  exact isClosed_le (continuous_const.add (continuous_const.mul continuous_id)).norm
    continuous_const

lemma cell_subset {u : Slope n} {v : Slope m} (hnm : n ≤ m)
    (he : u.a * v.b - v.a * u.b = stepSize u) : cell v ⊆ cell u := by
  intro x hx
  have hd := dvd_trans (pow_dvd_pow (2 : ℤ_[2]) (Nat.mul_le_mul_left 10 hnm)) hx
  have hs : (2 : ℤ_[2]) ^ (10*n) ∣ (stepSize u : ℤ_[2]) := by
    unfold stepSize
    split <;> simp
  rw [← he] at hs
  apply (v.unit.dvd_mul_left).mp
  rw [show (v.b : ℤ_[2]) * ((u.a : ℤ_[2]) + u.b * x) =
    ((u.a * v.b - v.a * u.b : ℤ) : ℤ_[2]) + u.b * ((v.a : ℤ_[2]) + v.b * x) by
      push_cast; ring]
  exact dvd_add hs (dvd_mul_of_dvd_right hd _)

lemma short_of_mem {u : Slope n} (h : x ∈ cell u) : Short x n u.a u.b :=
  ⟨.inr u.pos.ne', u.bound.trans_lt u.high, by rw [abs_of_pos u.pos]; exact u.high, h⟩

lemma common_den {u v : Slope n} (hn : 2 ≤ n) (hu : x ∈ cell u) (hv : x ∈ cell v) :
    u.b = v.b := by
  have he := (short_of_mem hu).det (short_of_mem hv) le_rfl (by omega)
  apply Int.dvd_antisymm u.pos.le v.pos.le
  · apply u.reduced.symm.dvd_of_dvd_mul_left
    rw [he]
    exact dvd_mul_left _ _
  · apply v.reduced.symm.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_left _ _

variable {N : ℕ → ℕ}

/-- Choose one path of primitive slopes, reading one bit at every transition. -/
lemma path_exists (hN : StrictMono N) (hstart : 2 ≤ N 0)
    (hg : ∀ i, 7 * N i < 3 * N (i + 1)) (s : ℕ → Bool) :
    ∃ u : ∀ i, Slope (N i), ∀ i,
      (u i).a * (u (i+1)).b - (u (i+1)).a * (u i).b = stepSize (u i) ∧
      Code (N (i+1)) (u (i+1)).b (s i) := by
  have avail (i : ℕ) (v : Slope (N i)) :=
    next_slope v (hstart.trans (hN.monotone (Nat.zero_le i))) (hg i) (s i)
  obtain ⟨v⟩ := first_slope hstart
  let u : ∀ i, Slope (N i) := Nat.rec (motive := fun i => Slope (N i)) v
    (fun i w => (avail i w).choose)
  exact ⟨u, fun i => (avail i (u i)).choose_spec⟩

lemma point_exists (hN : StrictMono N) (hstart : 2 ≤ N 0)
    (hg : ∀ i, 7 * N i < 3 * N (i + 1)) (s : ℕ → Bool) :
    ∃ x : ℤ_[2], (¬ ∃ q : ℚ, (x : ℚ_[2]) = q) ∧
      (∀ i, ∃ a b : ℤ, Short x (N i) a b) ∧
      ∀ i, ∃ u : Slope (N (i+1)), x ∈ cell u ∧ Code (N (i+1)) u.b (s i) := by
  obtain ⟨u, hu⟩ := path_exists hN hstart hg s
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => cell (u i)) (fun i => cell_subset (hN.monotone (Nat.le_succ i)) (hu i).1)
    (fun i => cell_nonempty _) (cell_closed _).isCompact (fun i => cell_closed _)
  have hmem (i : ℕ) : x ∈ cell (u i) := Set.mem_iInter.mp hx i
  have hs (i : ℕ) := short_of_mem (hmem i)
  refine ⟨x, ?_, fun i => ⟨_, _, hs i⟩, fun i => ⟨_, hmem (i+1), (hu i).2⟩⟩
  apply irrational_of_changing hN hstart hs
  intro i he
  exact step_nonzero (u i) ((hu i).1.symm.trans (sub_eq_zero.mpr he))

lemma supercritical (hN : StrictMono N) (hstart : 2 ≤ N 0)
    (hg : ∀ i, 7 * N i < 3 * N (i + 1)) :
    ∃ f : (ℕ → Bool) → ℤ_[2], Function.Injective f ∧
      ∀ s, (¬ ∃ q : ℚ, (f s : ℚ_[2]) = q) ∧ ∀ i, ∃ a b : ℤ, Short (f s) (N i) a b := by
  choose f hirr hp hc using point_exists hN hstart hg
  refine ⟨f, ?_, fun s => ⟨hirr s, hp s⟩⟩
  intro s t he
  funext i
  obtain ⟨u, hu, hsu⟩ := hc s i
  obtain ⟨v, hv, htv⟩ := hc t i
  rw [he] at hu
  have hden := common_den (hstart.trans (hN.monotone (Nat.zero_le _))) hu hv
  unfold Code at hsu htv
  rw [hden] at hsu
  exact Bool.eq_iff_iff.mpr (hsu.trans htv.symm)

/-- Sharp sampling in the two strict regimes for the dyadic short relation.
For every strictly increasing sequence of natural scales starting at least at two,
if successive ratios are eventually below 7/3, passing all sufficiently late scales
characterizes rationality. If all ratios exceed 7/3, there is an injective family
indexed by infinite binary sequences of irrational 2-adic integers passing every
scale. The test concerns the scalar arithmetic step of Theorem 4.1. -/
theorem sharp_dyadic_sampling (N : ℕ → ℕ) (hN : StrictMono N) (hstart : 2 ≤ N 0) :
    ((∃ k, ∀ i ≥ k, 3 * N (i + 1) < 7 * N i) →
      ∀ x : ℤ_[2], (∃ q : ℚ, (x : ℚ_[2]) = q) ↔ ∃ k, ∀ i ≥ k, Passes x (N i)) ∧
    ((∀ i, 7 * N i < 3 * N (i + 1)) →
      ∃ f : (ℕ → Bool) → ℤ_[2], Function.Injective f ∧
        ∀ s, (¬ ∃ q : ℚ, (f s : ℚ_[2]) = q) ∧ ∀ i, Passes (f s) (N i)) := by
  refine ⟨?_, supercritical hN hstart⟩
  intro hg x
  refine ⟨?_, subcritical hN hg⟩
  intro hx
  obtain ⟨a, b, _, k, hk⟩ := rational_short hN hx
  exact ⟨k, fun i hi => ⟨a, b, hk i hi⟩⟩

end DyadicSampling
