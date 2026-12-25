module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.Defs
public import Korenblum68a.Parseval

/-!
# Non-Vacuity & Sanity Bounds for `Challenge.lean`

Proves:
1. Antitonicity: if `c₁ ≤ c₂` and `KorenblumAdmissible c₂`, then `KorenblumAdmissible c₁`.
2. Korenblum's upper obstruction: for `c > 0`, `KorenblumAdmissible c → c ≤ 1 / Real.sqrt 2`
   (using the monomial pair `f(z) = 1`, `g(z) = c⁻¹ * z`).
3. Consequently `¬ KorenblumAdmissible 1` and `korenblumConst ≤ 1 / Real.sqrt 2`.
4. `KorenblumAdmissible c` with `0 < c < 1` implies `c ≤ korenblumConst`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Korenblum68a

/-- Antitonicity: smaller inner radius `c₁ ≤ c₂` imposes a stronger domination hypothesis,
hence admissibility at `c₂` implies admissibility at `c₁`. -/
theorem korenblumAdmissible_anti {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : KorenblumAdmissible c₂) : KorenblumAdmissible c₁ := by
  intro f g hf hg hdom
  exact h f g hf hg fun z hc₂ hz1 => hdom z (lt_of_le_of_lt hle hc₂) hz1

/-- Auxiliary: Bergman squared norm of the constant function `1` is `1`. -/
lemma bergmanNormSq_const_one : bergmanNormSq (fun _ : ℂ => (1 : ℂ)) = 1 := by
  have hd : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) unitDisk := differentiableOn_const 1
  rw [bergmanNormSq_eq_tsum hd]
  have hcoeff : ∀ k : ℕ, taylorCoeff (fun _ : ℂ => (1 : ℂ)) k = if k = 0 then 1 else 0 := by
    intro k
    unfold taylorCoeff
    cases k with
    | zero => simp [iteratedDeriv_zero]
    | succ n =>
      rw [iteratedDeriv_succ', deriv_const']
      simp
  rw [tsum_eq_single 0]
  · simp [hcoeff 0]
  · intro b hb
    simp [hcoeff b, hb]

/-- Auxiliary: Bergman squared norm of `z ↦ a * z` is `ENNReal.ofReal (‖a‖ ^ 2 / 2)`. -/
lemma bergmanNormSq_mul_id (a : ℂ) :
    bergmanNormSq (fun z : ℂ => a * z) = ENNReal.ofReal (‖a‖ ^ 2 / 2) := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => a * z) unitDisk :=
    (differentiableOn_const a).mul differentiableOn_id
  rw [bergmanNormSq_eq_tsum hd]
  have hcoeff : ∀ k : ℕ, taylorCoeff (fun z : ℂ => a * z) k = if k = 1 then a else 0 := by
    intro k
    unfold taylorCoeff
    cases k with
    | zero => simp [iteratedDeriv_zero]
    | succ n =>
      cases n with
      | zero =>
        rw [iteratedDeriv_one]
        have hderiv : deriv (fun z : ℂ => a * z) 0 = a := by
          have h := ((hasDerivAt_id (0 : ℂ)).const_mul a).deriv
          rwa [mul_one] at h
        simp [hderiv]
      | succ m =>
        have hd1 : deriv (fun z : ℂ => a * z) = fun _ : ℂ => a := by
          ext z
          have h := ((hasDerivAt_id z).const_mul a).deriv
          rwa [mul_one] at h
        rw [iteratedDeriv_succ', hd1, iteratedDeriv_succ', deriv_const']
        simp
  rw [tsum_eq_single 1]
  · rw [hcoeff 1]
    simp only [ite_true, Nat.cast_one]
    congr 1
    norm_num
  · intro b hb
    simp [hcoeff b, hb]

/-- Korenblum's monomial obstruction: `f(z) = 1`, `g(z) = c⁻¹ * z` forces `c ≤ 1 / √2`
for every `c > 0` with `KorenblumAdmissible c`. -/
theorem korenblumAdmissible_le_inv_sqrt_two {c : ℝ} (hc0 : 0 < c)
    (hadm : KorenblumAdmissible c) : c ≤ 1 / Real.sqrt 2 := by
  let f : ℂ → ℂ := fun _ => 1
  let g : ℂ → ℂ := fun z => ((c⁻¹ : ℝ) : ℂ) * z
  have hf : MemBergman f := by
    refine ⟨differentiableOn_const 1, ?_⟩
    rw [bergmanNormSq_const_one]; exact ENNReal.one_lt_top
  have hg : MemBergman g := by
    refine ⟨(differentiableOn_const _).mul differentiableOn_id, ?_⟩
    rw [bergmanNormSq_mul_id]; exact ENNReal.ofReal_lt_top
  have hdom : ∀ z : ℂ, c < ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖ := by
    intro z hcz _
    dsimp only [f, g]
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc0)]
    have h1 : c⁻¹ * c ≤ c⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hcz.le (inv_nonneg.mpr hc0.le)
    rwa [inv_mul_cancel₀ hc0.ne'] at h1
  have hnorm := hadm f g hf hg hdom
  rw [bergmanNormSq_const_one, bergmanNormSq_mul_id] at hnorm
  have h1le : (1 : ℝ) ≤ ‖((c⁻¹ : ℝ) : ℂ)‖ ^ 2 / 2 := by
    rw [← ENNReal.ofReal_one] at hnorm
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc0), inv_pow] at h1le
  have hc2 : c ^ 2 ≤ 1 / 2 := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
    have h2 : 2 * c ^ 2 ≤ 1 := by
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h1le
      have := mul_le_mul_of_nonneg_right this hc2_pos.le
      rwa [one_mul, inv_mul_cancel₀ hc2_pos.ne'] at this
    linarith
  have hsq : c ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hc2
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

/-- Non-vacuity: `c = 1` is NOT admissible. -/
theorem not_korenblumAdmissible_one : ¬ KorenblumAdmissible 1 := by
  intro h
  have hle := korenblumAdmissible_le_inv_sqrt_two zero_lt_one h
  have hsq : (1 : ℝ) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
    pow_le_pow_left₀ zero_le_one hle 2
  rw [one_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
  norm_num at hsq

/-- Upper bound on the Korenblum constant: `korenblumConst ≤ 1 / √2`. -/
theorem korenblumConst_le_inv_sqrt_two : korenblumConst ≤ 1 / Real.sqrt 2 := by
  unfold korenblumConst
  refine Real.sSup_le ?_ (by positivity)
  rintro c ⟨hc0, _, hadm⟩
  exact korenblumAdmissible_le_inv_sqrt_two hc0 hadm

/-- Any admissible `c ∈ (0, 1)` gives a lower bound `c ≤ korenblumConst`. -/
theorem le_korenblumConst_of_admissible {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hadm : KorenblumAdmissible c) : c ≤ korenblumConst := by
  unfold korenblumConst
  refine le_csSup ?_ ⟨hc0, hc1, hadm⟩
  exact ⟨1, fun x hx => hx.2.1.le⟩

end Korenblum68a
