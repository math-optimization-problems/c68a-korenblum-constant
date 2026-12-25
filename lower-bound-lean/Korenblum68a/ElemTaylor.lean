module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Elementary Taylor and Bernstein Positivity Bounds

Parameter-independent analytic inequalities extracted from the MIT base library:
1. Alternating Taylor bounds for `Real.exp (-x)` (degree-5 lower, degree-6 upper) and
   degree-6 lower bound + inverse upper bound for `Real.exp x` (`x ≥ 0`).
2. Rational two-sided bounds on `Real.log ((1 + u) / (1 - u))` for `0 ≤ u < 1` via the
   degree-9 odd-power series.
3. Division-free Bernstein positivity lemma for univariate polynomials on `[0, 1]`.
-/

open scoped BigOperators

@[expose] public section

namespace Korenblum68a

/-! ### 1. Exponential Taylor Bounds (`x ≥ 0`) -/

private lemma nonneg_of_hasDerivAt_nonneg (f f' : ℝ → ℝ) (hf0 : 0 ≤ f 0)
    (hd : ∀ y ≥ 0, HasDerivAt f (f' y) y) (hf' : ∀ y ≥ 0, 0 ≤ f' y) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
  exact hf0.trans (hmono le_rfl hx hx)

private lemma hasDerivAt_exp_neg (y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-y)) y := by
  have h := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)
  simpa [Function.comp_def] using h

lemma exp_neg_ge_one_sub (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

lemma exp_neg_le_taylor2 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
    (fun t => Real.exp (-t) - (1 - t)) (by norm_num) (fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2) y :=
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 2 y).div_const 2)
      convert h1.sub (hasDerivAt_exp_neg y) using 1; norm_num; ring)
    (fun y _ => by linarith [exp_neg_ge_one_sub y]) hx
  linarith

lemma exp_neg_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
    (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by norm_num) (fun y _ => by
      have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6) y :=
        (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)
      convert (hasDerivAt_exp_neg y).sub h2 using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_le_taylor2 hy]) hx
  linarith

lemma exp_neg_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)) (by norm_num) (fun y _ => by
      have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6 +
            (4 : ℕ) * y ^ (4 - 1) / 24) y :=
        ((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 4 y).div_const 24)
      convert h1.sub (hasDerivAt_exp_neg y) using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_ge_taylor3 hy]) hx
  linarith

/-- Degree-5 alternating Taylor lower bound for `exp (-x)` on `x ≥ 0`. -/
theorem exp_neg_ge_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
    (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t)) (by norm_num)
    (fun y _ => by
      have h2 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6 +
            (4 : ℕ) * y ^ (4 - 1) / 24 - (5 : ℕ) * y ^ (5 - 1) / 120) y :=
        (((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 5 y).div_const 120)
      convert (hasDerivAt_exp_neg y).sub h2 using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_le_taylor4 hy]) hx
  linarith

/-- Degree-6 alternating Taylor upper bound for `exp (-x)` on `x ≥ 0`. -/
theorem exp_neg_le_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720) -
      Real.exp (-t))
    (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120))
    (by norm_num) (fun y _ => by
      have h1 : HasDerivAt
          (fun t : ℝ => 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120 + t ^ 6 / 720)
          (0 - 1 + (2 : ℕ) * y ^ (2 - 1) / 2 - (3 : ℕ) * y ^ (3 - 1) / 6 +
            (4 : ℕ) * y ^ (4 - 1) / 24 - (5 : ℕ) * y ^ (5 - 1) / 120 +
            (6 : ℕ) * y ^ (6 - 1) / 720) y :=
        ((((((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).add
          ((hasDerivAt_pow 2 y).div_const 2)).sub ((hasDerivAt_pow 3 y).div_const 6)).add
          ((hasDerivAt_pow 4 y).div_const 24)).sub ((hasDerivAt_pow 5 y).div_const 120)).add
          ((hasDerivAt_pow 6 y).div_const 720)
      convert h1.sub (hasDerivAt_exp_neg y) using 1; norm_num; ring)
    (fun y hy => by linarith [exp_neg_ge_taylor5 hy]) hx
  linarith

/-- Degree-6 Taylor lower bound for `exp x` on `x ≥ 0`. -/
theorem exp_pos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Degree-8 Taylor lower bound for `exp x` on `x ≥ 0`. -/
theorem exp_pos_ge_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 +
      x ^ 7 / 5040 + x ^ 8 / 40320 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- Upper bound `exp x ≤ (taylor5 (-x))⁻¹` when `taylor5 (-x) > 0`. -/
theorem exp_le_inv_taylor5 {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) :
    Real.exp x ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)⁻¹ := by
  have h2 := inv_anti₀ hpos (exp_neg_ge_taylor5 hx)
  rwa [Real.exp_neg, inv_inv] at h2

/-! ### 2. Rational Two-Sided Bounds on `Real.log ((1 + u) / (1 - u))` -/

private lemma hasDerivAt_log_ratio {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
  have h1p : 0 < 1 + u := by linarith
  have h1m : 0 < 1 - u := by linarith
  have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu0, hu1]
  have hnum : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
    simpa using (hasDerivAt_id' u).const_add 1
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_id' u).const_sub 1
  have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) (2 / (1 - u) ^ 2) u := by
    convert hnum.div hden h1m.ne' using 1; ring
  convert hq.log (div_pos h1p h1m).ne' using 1
  field_simp [h1p.ne', h1m.ne', h1u2]
  ring

/-- Degree-9 rational lower bound for `log ((1 + u) / (1 - u))` on `0 ≤ u < 1`. -/
theorem log_ratio_ge_deg9 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) ≤ Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro y hy
      have h1 := (hasDerivAt_log_ratio hy.1 hy.2).continuousAt
      have h2 : ContinuousAt
          (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)) y := by fun_prop
      exact (h1.sub h2).continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1 := (hasDerivAt_log_ratio hy.1.le hy.2).differentiableAt
      have h2 : DifferentiableAt ℝ
          (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)) y := by fun_prop
      exact (h1.sub h2).differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1 := hasDerivAt_log_ratio hy.1.le hy.2
      have h2 : HasDerivAt
          (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9))
          (2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8)) y := by
        have hp1 := hasDerivAt_id' y
        have hp3 := (hasDerivAt_pow 3 y).div_const 3
        have hp5 := (hasDerivAt_pow 5 y).div_const 5
        have hp7 := (hasDerivAt_pow 7 y).div_const 7
        have hp9 := (hasDerivAt_pow 9 y).div_const 9
        convert ((((hp1.add hp3).add hp5).add hp7).add hp9).const_mul 2 using 1; norm_num
      rw [show deriv g y = 2 / (1 - y ^ 2) - 2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8) from (h1.sub h2).deriv]
      have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hdiff : 2 / (1 - y ^ 2) - 2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8) =
          2 * y ^ 10 / (1 - y ^ 2) := by
        field_simp [h1y2.ne']; ring
      rw [hdiff]; positivity
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  rw [hg0] at hge; dsimp only [g] at hge; linarith

/-- Degree-9 + geometric-tail rational upper bound for `log ((1 + u) / (1 - u))` on `0 ≤ u < 1`. -/
theorem log_ratio_le_deg9 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / (11 * (1 - u ^ 2))) := by
  let g : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (11 * (1 - t ^ 2))) -
      Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · intro y hy
      have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h1 := (hasDerivAt_log_ratio hy.1 hy.2).continuousAt
      have hc : ContinuousAt (fun t : ℝ => t ^ 11 / (11 * (1 - t ^ 2))) y :=
        (continuous_pow 11).continuousAt.div
          ((continuous_const.sub (continuous_pow 2)).const_mul 11).continuousAt
          (mul_ne_zero (by norm_num) h1y2)
      have h2 := ((by fun_prop : ContinuousAt
        (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) y).add hc).const_mul 2
      exact (h2.sub h1).continuousWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h1 := (hasDerivAt_log_ratio hy.1.le hy.2).differentiableAt
      have hq : DifferentiableAt ℝ (fun t : ℝ => t ^ 11 / (11 * (1 - t ^ 2))) y :=
        (differentiableAt_pow 11).div
          (((differentiableAt_const 1).sub (differentiableAt_pow 2)).const_mul 11)
          (mul_ne_zero (by norm_num) h1y2)
      have h2 := ((by fun_prop : DifferentiableAt ℝ
        (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9) y).add hq).const_mul 2
      exact (h2.sub h1).differentiableWithinAt
    · intro y hy
      rw [interior_Ico] at hy
      have h1y2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have h1 := hasDerivAt_log_ratio hy.1.le hy.2
      have hden : HasDerivAt (fun t : ℝ => 11 * (1 - t ^ 2)) (11 * (-2 * y)) y := by
        convert (((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_pow 2 y)).const_mul 11) using 1
        ring
      have htail : HasDerivAt (fun t : ℝ => t ^ 11 / (11 * (1 - t ^ 2)))
          ((11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) /
            (11 * (1 - y ^ 2)) ^ 2) y := by
        convert (hasDerivAt_pow 11 y).div hden (mul_ne_zero (by norm_num) h1y2.ne') using 1
      have h2 : HasDerivAt
          (fun t : ℝ => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 +
            t ^ 11 / (11 * (1 - t ^ 2))))
          (2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8 +
            (11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) /
              (11 * (1 - y ^ 2)) ^ 2)) y := by
        have hp1 := hasDerivAt_id' y
        have hp3 := (hasDerivAt_pow 3 y).div_const 3
        have hp5 := (hasDerivAt_pow 5 y).div_const 5
        have hp7 := (hasDerivAt_pow 7 y).div_const 7
        have hp9 := (hasDerivAt_pow 9 y).div_const 9
        convert (((((hp1.add hp3).add hp5).add hp7).add hp9).add htail).const_mul 2 using 1
        norm_num
      rw [show deriv g y = 2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8 +
            (11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) /
              (11 * (1 - y ^ 2)) ^ 2) -
          2 / (1 - y ^ 2) from (h2.sub h1).deriv]
      have hdiff : 2 * (1 + y ^ 2 + y ^ 4 + y ^ 6 + y ^ 8 +
            (11 * y ^ 10 * (11 * (1 - y ^ 2)) - y ^ 11 * (11 * (-2 * y))) /
              (11 * (1 - y ^ 2)) ^ 2) -
          2 / (1 - y ^ 2) = 4 * y ^ 12 / (11 * (1 - y ^ 2) ^ 2) := by
        field_simp [h1y2.ne']; ring
      rw [hdiff]; positivity
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hu0, hu1⟩ hu0
  rw [hg0] at hge; dsimp only [g] at hge; linarith

/-! ### 3. Division-Free Bernstein Positivity on `[0, 1]` -/

/-- Exact division-free conversion from monomial basis `∑_{j=0}^d a_j u^j` to scaled Bernstein basis:
`∑_{j=0}^d a_j u^j = ∑_{k=0}^d (∑_{j=0}^k a_j * (d - j).choose (k - j)) * u^k * (1 - u)^(d - k)`. -/
theorem poly_eq_bernstein_sum (d : ℕ) (a : ℕ → ℝ) (u : ℝ) :
    (∑ j ∈ Finset.range (d + 1), a j * u ^ j) =
      ∑ k ∈ Finset.range (d + 1),
        (∑ j ∈ Finset.range (k + 1), a j * ((d - j).choose (k - j) : ℝ)) *
          u ^ k * (1 - u) ^ (d - k) := by
  have hexp : ∀ j ∈ Finset.range (d + 1),
      a j * u ^ j =
        ∑ r ∈ Finset.range (d - j + 1),
          a j * ((d - j).choose r : ℝ) * u ^ (j + r) * (1 - u) ^ (d - (j + r)) := by
    intro j _
    have h1 : (1 : ℝ) = (u + (1 - u)) ^ (d - j) := by rw [add_sub_cancel, one_pow]
    calc a j * u ^ j
        = a j * u ^ j * (u + (1 - u)) ^ (d - j) := by rw [← h1, mul_one]
      _ = a j * u ^ j * ∑ r ∈ Finset.range (d - j + 1),
            u ^ r * (1 - u) ^ (d - j - r) * ((d - j).choose r : ℝ) := by rw [add_pow]
      _ = ∑ r ∈ Finset.range (d - j + 1),
            a j * ((d - j).choose r : ℝ) * u ^ (j + r) * (1 - u) ^ (d - (j + r)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [pow_add, Nat.sub_sub]; ring
  rw [Finset.sum_congr rfl hexp]
  have hL : (∑ j ∈ Finset.range (d + 1),
        ∑ r ∈ Finset.range (d - j + 1),
          a j * ((d - j).choose r : ℝ) * u ^ (j + r) * (1 - u) ^ (d - (j + r))) =
      ∑ j ∈ Finset.range (d + 1),
        ∑ k ∈ Finset.range (d + 1),
          if j ≤ k then a j * ((d - j).choose (k - j) : ℝ) * u ^ k * (1 - u) ^ (d - k) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => j + r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
    · intro r₁ _ r₂ _ h; omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨k - j, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro r _; simp
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range (d + 1)).filter (fun j => j ≤ k) = Finset.range (k + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt, Finset.sum_mul, Finset.sum_mul]

/-- Division-free Bernstein positivity: if every scaled Bernstein coefficient
`∑_{j=0}^k a_j * (d - j).choose (k - j)` is `≥ 0`, then `∑_{j=0}^d a_j u^j ≥ 0` on `[0, 1]`. -/
theorem poly_nonneg_of_bernstein_nonneg {d : ℕ} {a : ℕ → ℝ}
    (hB : ∀ k ∈ Finset.range (d + 1),
      0 ≤ ∑ j ∈ Finset.range (k + 1), a j * ((d - j).choose (k - j) : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ ∑ j ∈ Finset.range (d + 1), a j * u ^ j := by
  rw [poly_eq_bernstein_sum d a u]
  refine Finset.sum_nonneg fun k hk => ?_
  exact mul_nonneg (mul_nonneg (hB k hk) (pow_nonneg hu0 k))
    (pow_nonneg (sub_nonneg.mpr hu1) (d - k))

end Korenblum68a
