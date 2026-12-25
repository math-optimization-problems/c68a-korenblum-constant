module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.Parseval
public import Korenblum68a.HybridCriterion
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Annular Hardy Kernel Inequalities (Wikström 2026, Theorem 1.2)

Finite-Laurent-polynomial proof of Wikström's annular Hardy-space kernel
inequality: if `f, g` are holomorphic on `unitDisk` with `‖f z‖ ≤ ‖g z‖` on the annulus
`c < ‖z‖ < 1`, then for every `s > 0`,
`∑' k, ‖a_k‖² * h_s(k) ≤ ∑' k, ‖b_k‖² * h_s(k)`
where `q = c²` and `h_s(k) = (1 + s) q^k / (q^k + s)`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal Real BigOperators ComplexConjugate

@[expose] public section

namespace Korenblum68a

/-- The open annulus `A(c, 1) = {z ∈ ℂ : c < ‖z‖ < 1}`. -/
noncomputable def annulus (c : ℝ) : Set ℂ :=
  {z : ℂ | c < ‖z‖ ∧ ‖z‖ < 1}

lemma isOpen_annulus (c : ℝ) : IsOpen (annulus c) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma annulus_subset_unitDisk {c : ℝ} : annulus c ⊆ unitDisk :=
  fun _ hz => by simpa [unitDisk, Metric.mem_ball] using hz.2

/-- Removable-singularity quotient `ω = f / g` on `annulus c`:
if `f, g` are holomorphic on `unitDisk`, `g` is not identically zero on `unitDisk`,
and `‖f z‖ ≤ ‖g z‖` on `annulus c`, then there exists `ω : ℂ → ℂ` holomorphic on
`annulus c` such that `‖ω z‖ ≤ 1` and `f z = ω z * g z` for all `z ∈ annulus c`. -/
lemma exists_holomorphic_quotient {c : ℝ}
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) (hg : DifferentiableOn ℂ g unitDisk)
    (hg_ne : ∃ z ∈ unitDisk, g z ≠ 0)
    (hdom : ∀ z ∈ annulus c, ‖f z‖ ≤ ‖g z‖) :
    ∃ ω : ℂ → ℂ, DifferentiableOn ℂ ω (annulus c) ∧
      (∀ z ∈ annulus c, ‖ω z‖ ≤ 1) ∧
      (∀ z ∈ annulus c, f z = ω z * g z) := by
  let ω : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) (fun w => f w / g w)
  have hg_ana : AnalyticOnNhd ℂ g unitDisk := hg.analyticOnNhd Metric.isOpen_ball
  have hpre : IsPreconnected unitDisk := (convex_ball (0 : ℂ) 1).isPreconnected
  -- At every point `z₀ ∈ annulus c`, `g` is eventually nonzero on `𝓝[≠] z₀`.
  have hg_ev_ne : ∀ z₀ ∈ annulus c, ∀ᶠ w in 𝓝[≠] z₀, g w ≠ 0 := by
    intro z₀ hz₀
    rcases hg_ana.eqOn_zero_or_eventually_ne_zero_of_preconnected hpre with hzero | hne
    · exfalso
      rcases hg_ne with ⟨z₁, hz₁, hgz₁⟩
      exact hgz₁ (hzero hz₁)
    · have hdisj := Filter.disjoint_principal_right.mp ((mem_codiscreteWithin.mp hne) z₀ (annulus_subset_unitDisk hz₀))
      filter_upwards [hdisj, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (annulus_subset_unitDisk hz₀))] with w hw1 hw2
      by_contra h0
      exact hw1 ⟨hw2, by simpa using h0⟩
  -- Local neighborhood `U ⊆ annulus c` around `z₀` where `g ≠ 0` on `U \ {z₀}`:
  have hloc : ∀ z₀ ∈ annulus c, ∃ U : Set ℂ, IsOpen U ∧ z₀ ∈ U ∧ U ⊆ annulus c ∧
      (∀ w ∈ U \ {z₀}, g w ≠ 0) := by
    intro z₀ hz₀
    have h1 := hg_ev_ne z₀ hz₀
    rw [eventually_nhdsWithin_iff] at h1
    rcases mem_nhds_iff.mp h1 with ⟨V, hVsub, hVopen, hz₀V⟩
    refine ⟨V ∩ annulus c, hVopen.inter (isOpen_annulus c), ⟨hz₀V, hz₀⟩, Set.inter_subset_right, ?_⟩
    intro w ⟨⟨hwV, _⟩, hne⟩
    exact hVsub hwV hne
  -- On `U \ {z₀}`, `f / g` is differentiable and bounded by `1`, and coincides with `ω`!
  have hdiff_local : ∀ z₀ ∈ annulus c, DifferentiableAt ℂ ω z₀ ∧ ‖ω z₀‖ ≤ 1 ∧ f z₀ = ω z₀ * g z₀ := by
    intro z₀ hz₀
    rcases hloc z₀ hz₀ with ⟨U, hUopen, hz₀U, hUsub, hgU⟩
    have hq_diff : DifferentiableOn ℂ (fun w => f w / g w) (U \ {z₀}) := by
      intro w hw
      have hwd : w ∈ unitDisk := annulus_subset_unitDisk (hUsub hw.1)
      exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hwd)).div
        (hg.differentiableAt (Metric.isOpen_ball.mem_nhds hwd)) (hgU w hw)).differentiableWithinAt
    have hq_bdd : BddAbove (norm ∘ (fun w => f w / g w) '' (U \ {z₀})) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      simp only [Function.comp_apply, norm_div]
      exact div_le_one_of_le₀ (hdom w (hUsub hw.1)) (norm_nonneg _)
    have hrem : DifferentiableOn ℂ (Function.update (fun w => f w / g w) z₀ (ω z₀)) U :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (hUopen.mem_nhds hz₀U) hq_diff hq_bdd
    -- Show `ω` agrees with `Function.update (f / g) z₀ (ω z₀)` on `U`!
    have hagree : Set.EqOn ω (Function.update (fun w => f w / g w) z₀ (ω z₀)) U := by
      intro w hw
      by_cases hweq : w = z₀
      · subst hweq; simp
      · rw [Function.update_of_ne hweq]
        have hcont_at : ContinuousAt (fun x => f x / g x) w := by
          have hwd : w ∈ unitDisk := annulus_subset_unitDisk (hUsub hw)
          exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hwd)).continuousAt).div
            ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds hwd)).continuousAt) (hgU w ⟨hw, hweq⟩)
        have htend : Tendsto (fun x => f x / g x) (𝓝[≠] w) (𝓝 (f w / g w)) :=
          hcont_at.tendsto.mono_left nhdsWithin_le_nhds
        exact htend.limUnder_eq
    have hω_diff_at : DifferentiableAt ℂ ω z₀ :=
      (hrem.congr hagree).differentiableAt (hUopen.mem_nhds hz₀U)
    -- Show `‖ω z₀‖ ≤ 1` by continuity from `U \ {z₀}`:
    have hω_norm : ‖ω z₀‖ ≤ 1 := by
      have htend : Tendsto (fun w => ‖ω w‖) (𝓝[≠] z₀) (𝓝 ‖ω z₀‖) :=
        hω_diff_at.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ w in 𝓝[≠] z₀, ‖ω w‖ ≤ 1 := by
        filter_upwards [nhdsWithin_le_nhds (hUopen.mem_nhds hz₀U), self_mem_nhdsWithin] with w hwU hwne
        rw [hagree hwU, Function.update_of_ne hwne, norm_div]
        exact div_le_one_of_le₀ (hdom w (hUsub hwU)) (norm_nonneg _)
      exact le_of_tendsto htend hev
    -- Show `f z₀ = ω z₀ * g z₀`:
    have hω_mul : f z₀ = ω z₀ * g z₀ := by
      by_cases hgz : g z₀ = 0
      · have hfz : f z₀ = 0 := by
          have h1 := hdom z₀ hz₀
          rw [hgz, norm_zero] at h1
          exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
        rw [hfz, hgz, mul_zero]
      · have hcont_at : ContinuousAt (fun x => f x / g x) z₀ := by
          have hzd : z₀ ∈ unitDisk := annulus_subset_unitDisk hz₀
          exact ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hzd)).continuousAt).div
            ((hg.differentiableAt (Metric.isOpen_ball.mem_nhds hzd)).continuousAt) hgz
        have hval : ω z₀ = f z₀ / g z₀ :=
          (hcont_at.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
        rw [hval, div_mul_cancel₀ _ hgz]
    exact ⟨hω_diff_at, hω_norm, hω_mul⟩
  exact ⟨ω,
    fun z hz => (hdiff_local z hz).1.differentiableWithinAt,
    fun z hz => (hdiff_local z hz).2.1,
    fun z hz => (hdiff_local z hz).2.2⟩

/-- Circle mean of a holomorphic function on `annulus c` is independent of the radius `r ∈ (c, 1)`. -/
lemma circleMean_eq_of_differentiableOn_annulus {c : ℝ} (hc0 : 0 < c) {Φ : ℂ → ℂ}
    (hΦ : DifferentiableOn ℂ Φ (annulus c)) {r₁ r₂ : ℝ}
    (hr₁ : c < r₁) (hr₁' : r₁ < 1) (hr₂ : c < r₂) (hr₂' : r₂ < 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Φ ((r₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ ((r₂ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
  -- Symmetric reduction to `r₁ ≤ r₂`:
  suffices hle : ∀ a b : ℝ, c < a → a ≤ b → b < 1 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Φ ((b : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ ((a : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) by
    rcases le_total r₁ r₂ with h | h
    · exact (hle r₁ r₂ hr₁ h hr₂').symm
    · exact hle r₂ r₁ hr₂ h hr₁'
  intro a b ha hab hb
  have ha0 : 0 < a := hc0.trans ha
  have hsub : Metric.closedBall (0 : ℂ) b \ Metric.ball (0 : ℂ) a ⊆ annulus c := by
    intro z hz
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball, not_lt] at hz
    exact ⟨lt_of_lt_of_le ha hz.2, lt_of_le_of_lt hz.1 hb⟩
  have hci := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
    (c := (0 : ℂ)) (r := a) (R := b) ha0 hab Set.countable_empty
    (hΦ.continuousOn.mono hsub)
    (fun z hz => hΦ.differentiableAt ((isOpen_annulus c).mem_nhds (hsub ⟨Metric.ball_subset_closedBall hz.1.1, fun h => hz.1.2 (Metric.ball_subset_closedBall h)⟩)))
  -- Unfold `circleIntegral` on both sides: `∮ z in C(0, R), z⁻¹ * Φ z = I * ∫ θ in 0..2π, Φ (R * exp (θ * I))`!
  have hunfold : ∀ R : ℝ, 0 < R →
      (∮ z in C((0 : ℂ), R), (z - 0)⁻¹ • Φ z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    intro R hR
    simp only [circleIntegral, sub_zero, smul_eq_mul, circleMap, zero_add, deriv_circleMap]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hne : (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (Complex.exp_ne_zero _)
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [mul_comm]
    rw [hexp]
    have hne' : (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := hexp ▸ hne
    calc ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * Complex.I) *
          (((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹ * Φ ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        = Complex.I * (((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))⁻¹) *
            Φ ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by ring
      _ = Complex.I * Φ ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
            rw [mul_inv_cancel₀ hne', mul_one]
  rw [hunfold b (ha0.trans_le hab), hunfold a ha0] at hci
  exact mul_left_cancel₀ Complex.I_ne_zero hci

/-- **Wikström (2026) Theorem 1.2 (Annular Hardy Kernel Inequalities).**
If `f, g` are holomorphic on `unitDisk` with `‖f z‖ ≤ ‖g z‖` on `annulus c`,
then for every `s > 0`,
`∑' k, ‖taylorCoeff f k‖² * kernelWeight (c^2) s k ≤ ∑' k, ‖taylorCoeff g k‖² * kernelWeight (c^2) s k`. -/
theorem annular_hardy_kernel_ineq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) (hg : DifferentiableOn ℂ g unitDisk)
    (hdom : ∀ z ∈ annulus c, ‖f z‖ ≤ ‖g z‖)
    {s : ℝ} (hs : 0 < s) :
    (∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 * kernelWeight (c ^ 2) s k) ≤
    (∑' k : ℕ, ‖taylorCoeff g k‖ ^ 2 * kernelWeight (c ^ 2) s k) := by
  set q : ℝ := c ^ 2
  have hq0 : 0 < q := sq_pos_of_pos hc0
  have hq1 : q < 1 := by nlinarith
  -- Summability of `‖a_k‖² * q^k` and `‖b_k‖² * q^k` (from `circle_parseval` at `r = c`)!
  have ha_q_sum : Summable (fun k : ℕ => ‖taylorCoeff f k‖ ^ 2 * q ^ k) := by
    have h := (circle_parseval hf hc0.le hc1).summable
    exact h.congr fun k => by simp [q, pow_mul]
  have hb_q_sum : Summable (fun k : ℕ => ‖taylorCoeff g k‖ ^ 2 * q ^ k) := by
    have h := (circle_parseval hg hc0.le hc1).summable
    exact h.congr fun k => by simp [q, pow_mul]
  -- Define reduced weight `w j = q ^ j / (q ^ j + s) = (1 + s * q⁻¹ ^ j)⁻¹`.
  let w : ℕ → ℝ := fun j => q ^ j / (q ^ j + s)
  have hw_pos : ∀ j, 0 < w j := fun j => div_pos (pow_pos hq0 j) (add_pos (pow_pos hq0 j) hs)
  have hw_le : ∀ j, w j ≤ s⁻¹ * q ^ j := fun j => by
    have hden : s ≤ q ^ j + s := le_add_of_nonneg_left (pow_pos hq0 j).le
    calc q ^ j / (q ^ j + s) ≤ q ^ j / s := by gcongr
      _ = s⁻¹ * q ^ j := by ring
  have ha_w_sum : Summable (fun j : ℕ => ‖taylorCoeff f j‖ ^ 2 * w j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (hw_pos j).le)
      (fun j => by
        calc ‖taylorCoeff f j‖ ^ 2 * w j ≤ ‖taylorCoeff f j‖ ^ 2 * (s⁻¹ * q ^ j) :=
              mul_le_mul_of_nonneg_left (hw_le j) (sq_nonneg _)
          _ = s⁻¹ * (‖taylorCoeff f j‖ ^ 2 * q ^ j) := by ring)
      (ha_q_sum.mul_left s⁻¹)
  have hb_w_sum : Summable (fun j : ℕ => ‖taylorCoeff g j‖ ^ 2 * w j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (hw_pos j).le)
      (fun j => by
        calc ‖taylorCoeff g j‖ ^ 2 * w j ≤ ‖taylorCoeff g j‖ ^ 2 * (s⁻¹ * q ^ j) :=
              mul_le_mul_of_nonneg_left (hw_le j) (sq_nonneg _)
          _ = s⁻¹ * (‖taylorCoeff g j‖ ^ 2 * q ^ j) := by ring)
      (hb_q_sum.mul_left s⁻¹)
  -- Reduce to `∑' j, ‖a_j‖² * w j ≤ ∑' j, ‖b_j‖² * w j` (since `kernelWeight q s j = (1 + s) * w j`)!
  suffices hred : (∑' j : ℕ, ‖taylorCoeff f j‖ ^ 2 * w j) ≤ ∑' j : ℕ, ‖taylorCoeff g j‖ ^ 2 * w j by
    have heq_f : (fun j => ‖taylorCoeff f j‖ ^ 2 * kernelWeight q s j) =
        fun j => (1 + s) * (‖taylorCoeff f j‖ ^ 2 * w j) := by
      ext j; unfold kernelWeight; dsimp only [w]; ring
    have heq_g : (fun j => ‖taylorCoeff g j‖ ^ 2 * kernelWeight q s j) =
        fun j => (1 + s) * (‖taylorCoeff g j‖ ^ 2 * w j) := by
      ext j; unfold kernelWeight; dsimp only [w]; ring
    rw [heq_f, heq_g, tsum_mul_left, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hred (by linarith)
  -- Case split: is `g ≡ 0` on `unitDisk`?
  by_cases hg0 : ∃ z ∈ unitDisk, g z ≠ 0
  · -- Nonzero `g`: construct holomorphic `ω = f / g` on `annulus c` with `‖ω‖ ≤ 1` and `f = ω * g`!
    obtain ⟨ω, hω_diff, hω_norm, hω_eq⟩ := exists_holomorphic_quotient hf hg hg0 hdom
    -- It suffices to prove for every `N : ℕ`: `S_a(N) := ∑ j ∈ range N, ‖a_j‖² * w j ≤ ∑' j, ‖b_j‖² * w j`!
    refine ha_w_sum.tsum_le_of_sum_le fun sFin => ?_
    obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range sFin
    have hsub : (∑ j ∈ sFin, ‖taylorCoeff f j‖ ^ 2 * w j) ≤
        ∑ j ∈ Finset.range N, ‖taylorCoeff f j‖ ^ 2 * w j :=
      Finset.sum_le_sum_of_subset_of_nonneg hN fun j _ _ => mul_nonneg (sq_nonneg _) (hw_pos j).le
    refine hsub.trans ?_
    set Sa : ℝ := ∑ j ∈ Finset.range N, ‖taylorCoeff f j‖ ^ 2 * w j
    set Sb : ℝ := ∑' j : ℕ, ‖taylorCoeff g j‖ ^ 2 * w j
    have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hw_pos j).le
    have hSb_nn : 0 ≤ Sb := tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (hw_pos j).le
    -- Define the finite Laurent polynomial `F_N(z) = ∑_{j < N} conj(a_j) * w_j * z^(-j)`!
    let F : ℂ → ℂ := fun z =>
      ∑ j ∈ Finset.range N, (conj (taylorCoeff f j) * (w j : ℂ)) * z ^ (-(j : ℤ))
    let G : ℂ → ℂ := fun z => ω z * F z
    have hF_diff : DifferentiableOn ℂ F (annulus c) := by
      refine DifferentiableOn.fun_sum fun j _ => ?_
      refine (differentiableOn_const _).mul ?_
      intro z hz
      have hzne : z ≠ 0 := by
        intro h0; have := hz.1; rw [h0, norm_zero] at this; linarith
      exact (differentiableAt_zpow.mpr (Or.inl hzne)).differentiableWithinAt
    have hG_diff : DifferentiableOn ℂ G (annulus c) := hω_diff.mul hF_diff
    -- Fix a reference radius `r₀ = (c + 1) / 2 ∈ (c, 1)` to define Laurent coefficients `G_c(n)`!
    set r₀ : ℝ := (c + 1) / 2
    have hr₀_lo : c < r₀ := by dsimp only [r₀]; linarith
    have hr₀_hi : r₀ < 1 := by dsimp only [r₀]; linarith
    have hr₀_pos : 0 < r₀ := hc0.trans hr₀_lo
    let Gc : ℤ → ℂ := fun n =>
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        G ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n)
    -- Step A: For ANY `r ∈ (c, 1)` and `n : ℤ`, `fourierCoeffOn h2pi (θ ↦ G (r e^{iθ})) n = Gc n * r^n`!
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hG_fc : ∀ (r : ℝ), c < r → r < 1 → ∀ n : ℤ,
        fourierCoeffOn h2pi (fun θ : ℝ => G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) n =
        Gc n * (r : ℂ) ^ n := by
      intro r hrc hr1 n
      have hr0 : 0 < r := hc0.trans hrc
      -- By `circleMean_eq_of_differentiableOn_annulus` applied to `z ↦ G z * z ^ (-n)`:
      have hΦ_diff : DifferentiableOn ℂ (fun z => G z * z ^ (-n)) (annulus c) := by
        refine hG_diff.mul fun z hz => ?_
        have hzne : z ≠ 0 := fun h0 => by have := hz.1; rw [h0, norm_zero] at this; linarith
        exact (differentiableAt_zpow.mpr (Or.inl hzne)).differentiableWithinAt
      have hmean := circleMean_eq_of_differentiableOn_annulus hc0 hΦ_diff hrc hr1 hr₀_lo hr₀_hi
      rw [fourierCoeffOn_eq_integral]
      simp only [sub_zero, one_div, Complex.real_smul]
      -- Simplify `fourier (-n) ↑θ • G (r e^{iθ}) = (r : ℂ)^n * (G (r e^{iθ}) * (r e^{iθ})^(-n))`!
      have hpt : ∀ θ : ℝ,
          fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          (r : ℂ) ^ n * (G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n)) := by
        intro θ
        rw [smul_eq_mul, fourier_coe_apply]
        have h2piC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
        have hexp_inv : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n) =
            (r : ℂ) ^ (-n) * Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) := by
          rw [mul_zpow, ← Complex.exp_int_mul]
          congr 2; push_cast; ring
        have hfour : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑θ / ↑(2 * Real.pi - 0)) =
            Complex.exp (-(Complex.I * (n : ℂ) * (θ : ℂ))) := by
          congr 1; simp only [sub_zero]; push_cast; field_simp [h2piC]
        rw [hexp_inv, hfour]
        calc Complex.exp (-(Complex.I * ↑n * ↑θ)) * G (↑r * Complex.exp (Complex.I * ↑θ))
            = ((r : ℂ) ^ n * (r : ℂ) ^ (-n)) *
                (Complex.exp (-(Complex.I * ↑n * ↑θ)) * G (↑r * Complex.exp (Complex.I * ↑θ))) := by
                rw [← zpow_add₀ hrC, add_neg_cancel, zpow_zero, one_mul]
          _ = (r : ℂ) ^ n * (G (↑r * Complex.exp (Complex.I * ↑θ)) *
                ((r : ℂ) ^ (-n) * Complex.exp (-(Complex.I * ↑n * ↑θ)))) := by ring
      have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (r : ℂ) ^ n * (G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n)) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        exact hpt θ
      rw [hint_eq, intervalIntegral.integral_const_mul, hmean]
      dsimp only [Gc]
      push_cast; ring
    -- Step B: Bessel on any finite set `M : ℕ` of nonpositive indices `{-0, -1, ..., -(M-1)}`:
    -- `∑ j < M, ‖Gc (-j)‖² * (1 + s * q^(-j)) ≤ Sa`!
    have hBessel_G : ∀ M : ℕ,
        (∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * (1 + s * q ^ (-(j : ℤ)))) ≤ Sa := by
      intro M
      -- For every `r ∈ (c, 1)`, Parseval on `G(r e^{iθ})` and `‖G‖ ≤ ‖F‖` gives:
      -- `∑ j < M, ‖Gc (-j)‖² * r^(-2j) ≤ ∑ j < N, ‖a_j‖² * w_j² * r^(-2j)`!
      have h_at_r : ∀ r : ℝ, c < r → r < 1 →
          (∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * (r ^ 2) ^ (-(j : ℤ))) ≤
          ∑ j ∈ Finset.range N, (‖taylorCoeff f j‖ ^ 2 * w j ^ 2) * (r ^ 2) ^ (-(j : ℤ)) := by
        intro r hrc hr1
        have hr0 : 0 < r := hc0.trans hrc
        let gG : ℝ → ℂ := fun θ => G ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        let gF : ℝ → ℂ := fun θ => F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        have hmap_mem : ∀ θ : ℝ, (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ annulus c := by
          intro θ
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [annulus, hn, abs_of_pos hr0, hrc, hr1]
        have hgG_cont : Continuous gG :=
          hG_diff.continuousOn.comp_continuous (by fun_prop) hmap_mem
        have hgF_cont : Continuous gF :=
          hF_diff.continuousOn.comp_continuous (by fun_prop) hmap_mem
        have hgG_memLp : MemLp gG 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
          (MeasureTheory.memLp_two_iff_integrable_sq_norm hgG_cont.aestronglyMeasurable).mpr
            (((hgG_cont.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
        have hPG := hasSum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := 2 * Real.pi) h2pi hgG_memLp
        simp only [sub_zero, smul_eq_mul] at hPG
        -- Bound `∑ j < M, ‖fourierCoeffOn h2pi gG (-j)‖² ≤ (2π)⁻¹ ∫ ‖gG‖²`:
        have hsum_le_G : (∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * (r ^ 2) ^ (-(j : ℤ))) ≤
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖gG θ‖ ^ 2 := by
          let S_idx : Finset ℤ := (Finset.range M).image (fun j : ℕ => -(j : ℤ))
          have h1 : (∑ n ∈ S_idx, ‖fourierCoeffOn h2pi gG n‖ ^ 2) ≤
              (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖gG θ‖ ^ 2 := by
            rw [← hPG.tsum_eq]
            exact hPG.summable.sum_le_tsum S_idx (fun _ _ => sq_nonneg _)
          have h2 : (∑ n ∈ S_idx, ‖fourierCoeffOn h2pi gG n‖ ^ 2) =
              ∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * (r ^ 2) ^ (-(j : ℤ)) := by
            rw [Finset.sum_image (fun a _ b _ h => by omega)]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hG_fc r hrc hr1 (-(j : ℤ)), norm_mul, mul_pow, norm_zpow, Complex.norm_real,
              Real.norm_of_nonneg hr0.le, ← zpow_natCast (r ^ (-(j : ℤ))) 2, ← zpow_mul,
              mul_comm (-(j : ℤ)) ((2 : ℕ) : ℤ), zpow_mul, zpow_natCast]
          linarith
        -- Bound `∫ ‖gG‖² ≤ ∫ ‖gF‖²` since `‖ω‖ ≤ 1`:
        have hG_le_F : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖gG θ‖ ^ 2 ≤
            (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖gF θ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          apply intervalIntegral.integral_mono_on h2pi.le
            ((hgG_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi)) ((hgF_cont.norm.pow 2).intervalIntegrable 0 (2 * Real.pi))
          intro θ _
          have hle1 : ‖gG θ‖ ≤ ‖gF θ‖ := by
            dsimp only [gG, gF, G]
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hω_norm _ (hmap_mem θ))
          exact pow_le_pow_left₀ (norm_nonneg _) hle1 2
        -- Compute `(2π)⁻¹ ∫ ‖gF‖² = ∑_{j < N} ‖a_j‖² w_j² r^(-2j)` directly by expanding `‖F‖² = F * conj F`!
        have hF_norm_sq : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖gF θ‖ ^ 2 =
            ∑ j ∈ Finset.range N, (‖taylorCoeff f j‖ ^ 2 * w j ^ 2) * (r ^ 2) ^ (-(j : ℤ)) := by
          -- Apply `hasSum_sq_fourierCoeffOn` to `gF`, or expand `F * conj F` directly.
          have hexp_sq : ∀ θ : ℝ, ((‖gF θ‖ ^ 2 : ℝ) : ℂ) =
              ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
                ((conj (taylorCoeff f j) * (w j : ℂ)) * (taylorCoeff f l * (w l : ℂ)) *
                  (r : ℂ) ^ (-(j : ℤ) - (l : ℤ))) *
                Complex.exp (Complex.I * (((l : ℤ) - (j : ℤ)) : ℂ) * (θ : ℂ)) := by
            intro θ
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
            -- Wait: `Complex.mul_conj z = ↑(Complex.normSq z)`!
            dsimp only [gF, F]
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
            have hzpow : ∀ k : ℕ, ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(k : ℤ)) =
                (r : ℂ) ^ (-(k : ℤ)) * Complex.exp (Complex.I * (-(k : ℤ) : ℂ) * (θ : ℂ)) := by
              intro k
              rw [mul_zpow, ← Complex.exp_int_mul]; congr 2; push_cast; ring
            have hconj_e : conj (Complex.exp (Complex.I * (-(l : ℤ) : ℂ) * (θ : ℂ))) =
                Complex.exp (Complex.I * ((l : ℤ) : ℂ) * (θ : ℂ)) := by
              rw [← Complex.exp_conj]
              congr 1
              simp [Complex.conj_I, Complex.conj_ofReal]
            rw [hzpow j, hzpow l, map_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal,
              map_zpow₀, Complex.conj_ofReal, hconj_e]
            have hadd_e : Complex.exp (Complex.I * -(j : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * (l : ℂ) * (θ : ℂ)) =
                Complex.exp (Complex.I * ((l : ℂ) - (j : ℂ)) * (θ : ℂ)) := by
              rw [← Complex.exp_add]; congr 1; ring
            have hadd_r : (r : ℂ) ^ (-(j : ℤ)) * (r : ℂ) ^ (-(l : ℤ)) =
                (r : ℂ) ^ (-(j : ℤ) - (l : ℤ)) := by
              rw [← zpow_add₀ hrC, sub_eq_add_neg]
            push_cast
            rw [← hadd_r, ← hadd_e]
            ring
          -- Integrate over `[0, 2π]` in `ℂ` and extract real parts.
          have hC_int : (((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖gF θ‖ ^ 2 : ℝ) : ℂ) =
              ((∑ j ∈ Finset.range N, (‖taylorCoeff f j‖ ^ 2 * w j ^ 2) * (r ^ 2) ^ (-(j : ℤ)) : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
              ← intervalIntegral.integral_ofReal]
            have hint_eq := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 2 * Real.pi) fun θ _ => hexp_sq θ
            rw [hint_eq]
            have hsum_int : ∀ (s1 : Finset ℕ) (φ : ℕ → ℝ → ℂ),
                (∀ i ∈ s1, IntervalIntegrable (φ i) volume 0 (2 * Real.pi)) →
                (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s1, φ i θ) =
                ∑ i ∈ s1, ∫ θ in (0 : ℝ)..(2 * Real.pi), φ i θ := by
              intro s1 φ hφ
              induction s1 using Finset.induction with
              | empty => simp
              | @insert i s1 hi ih =>
                have h1 := hφ i (Finset.mem_insert_self i s1)
                have h2 : IntervalIntegrable (fun θ => ∑ j ∈ s1, φ j θ) volume 0 (2 * Real.pi) := by
                  have h := IntervalIntegrable.sum s1 fun j hj => hφ j (Finset.mem_insert_of_mem hj)
                  convert h using 1; ext θ; simp
                have hf_eq : (fun θ => ∑ j ∈ insert i s1, φ j θ) = fun θ => φ i θ + ∑ j ∈ s1, φ j θ := by
                  ext θ; exact Finset.sum_insert hi
                rw [hf_eq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hi,
                  ih fun j hj => hφ j (Finset.mem_insert_of_mem hj)]
            rw [hsum_int _ _ fun j _ =>
              (by fun_prop : Continuous fun θ : ℝ => ∑ l ∈ Finset.range N,
                ((conj (taylorCoeff f j) * (w j : ℂ)) * (taylorCoeff f l * (w l : ℂ)) *
                  (r : ℂ) ^ (-(j : ℤ) - (l : ℤ))) *
                Complex.exp (Complex.I * (((l : ℤ) - (j : ℤ)) : ℂ) * (θ : ℂ))).intervalIntegrable _ _]
            rw [Finset.mul_sum]
            push_cast
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hsum_int _ _ fun l _ =>
              (by fun_prop : Continuous fun θ : ℝ =>
                ((conj (taylorCoeff f j) * (w j : ℂ)) * (taylorCoeff f l * (w l : ℂ)) *
                  (r : ℂ) ^ (-(j : ℤ) - (l : ℤ))) *
                Complex.exp (Complex.I * ((l : ℂ) - (j : ℂ)) * (θ : ℂ))).intervalIntegrable _ _]
            rw [Finset.mul_sum]
            have hterm_l : ∀ l ∈ Finset.range N,
                (2 * (Real.pi : ℂ))⁻¹ *
                  ∫ θ in (0 : ℝ)..(2 * Real.pi),
                    conj (taylorCoeff f j) * ↑(w j) * (taylorCoeff f l * ↑(w l)) * ↑r ^ (-(j : ℤ) - (l : ℤ)) *
                      Complex.exp (Complex.I * ((l : ℂ) - (j : ℂ)) * ↑θ) =
                if l = j then ((‖taylorCoeff f j‖ : ℂ) ^ 2 * (w j : ℂ) ^ 2) * ((r : ℂ) ^ 2) ^ (-(j : ℤ)) else 0 := by
              intro l _
              have hcast_lj : ((l : ℂ) - (j : ℂ)) = (((l : ℤ) - (j : ℤ) : ℤ) : ℂ) := by push_cast; rfl
              rw [hcast_lj, intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹,
                mul_assoc, integral_fourier_exp_mul ((l : ℤ) - (j : ℤ))]
              by_cases hlj : l = j
              · subst hlj
                simp only [sub_self, ↓reduceIte, mul_one]
                have hnorm : conj (taylorCoeff f l) * taylorCoeff f l = (‖taylorCoeff f l‖ ^ 2 : ℂ) := by
                  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
                have hrz : (r : ℂ) ^ (-(l : ℤ) - (l : ℤ)) = ((r : ℂ) ^ 2) ^ (-(l : ℤ)) := by
                  rw [← zpow_natCast (r : ℂ) 2, ← zpow_mul]; congr 1; omega
                calc conj (taylorCoeff f l) * ↑(w l) * (taylorCoeff f l * ↑(w l)) * ↑r ^ (-(l : ℤ) - (l : ℤ))
                    = (conj (taylorCoeff f l) * taylorCoeff f l) * (↑(w l) ^ 2) * (↑r ^ (-(l : ℤ) - (l : ℤ))) := by ring
                  _ = ↑‖taylorCoeff f l‖ ^ 2 * ↑(w l) ^ 2 * (↑r ^ 2) ^ (-(l : ℤ)) := by rw [hnorm, hrz]
              · have hne : (l : ℤ) - (j : ℤ) ≠ 0 := by omega
                simp [hne, hlj]
            rw [Finset.sum_congr rfl hterm_l, Finset.sum_ite_eq']
            simp [‹j ∈ Finset.range N›]
          exact Complex.ofReal_injective hC_int
        linarith
      -- Pass to `r → 1⁻` and `r → c⁺` on the FINITE sums, then add with weights `1` and `s`!
      have h_tendsto_sum : ∀ {l : Filter ℝ} (s0 : Finset ℕ) (a : ℕ → ℝ) (x : ℝ),
          x ≠ 0 → Tendsto id l (𝓝 x) →
          Tendsto (fun r : ℝ => ∑ j ∈ s0, a j * (r ^ 2) ^ (-(j : ℤ))) l
            (𝓝 (∑ j ∈ s0, a j * (x ^ 2) ^ (-(j : ℤ)))) := by
        intro l s0 a x hx hxl
        induction s0 using Finset.induction with
        | empty => simpa using tendsto_const_nhds
        | @insert j s0 hj ih =>
          have h1 : Tendsto (fun r : ℝ => a j * (r ^ 2) ^ (-(j : ℤ))) l
              (𝓝 (a j * (x ^ 2) ^ (-(j : ℤ)))) :=
            ((continuousAt_const.mul (ContinuousAt.zpow₀ (f := fun r : ℝ => r ^ 2) (m := -(j : ℤ))
              (continuous_pow 2).continuousAt (Or.inl (pow_ne_zero 2 hx)))).tendsto).comp hxl
          simpa [Finset.sum_insert hj] using h1.add ih
      have h_at_1 : (∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2) ≤
          ∑ j ∈ Finset.range N, ‖taylorCoeff f j‖ ^ 2 * w j ^ 2 := by
        have hlimL := h_tendsto_sum (Finset.range M) (fun j => ‖Gc (-(j : ℤ))‖ ^ 2) 1 one_ne_zero
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
        have hlimR := h_tendsto_sum (Finset.range N) (fun j => ‖taylorCoeff f j‖ ^ 2 * w j ^ 2) 1 one_ne_zero
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1)))
        simp only [one_pow, one_zpow, mul_one] at hlimL hlimR
        exact le_of_tendsto_of_tendsto hlimL hlimR (by
          filter_upwards [Ioo_mem_nhdsLT hc1] with r hr
          exact h_at_r r hr.1 hr.2)
      have h_at_c : (∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * q ^ (-(j : ℤ))) ≤
          ∑ j ∈ Finset.range N, (‖taylorCoeff f j‖ ^ 2 * w j ^ 2) * q ^ (-(j : ℤ)) := by
        have hlimL := h_tendsto_sum (Finset.range M) (fun j => ‖Gc (-(j : ℤ))‖ ^ 2) c hc0.ne'
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi c)))
        have hlimR := h_tendsto_sum (Finset.range N) (fun j => ‖taylorCoeff f j‖ ^ 2 * w j ^ 2) c hc0.ne'
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi c)))
        exact le_of_tendsto_of_tendsto hlimL hlimR (by
          filter_upwards [Ioo_mem_nhdsGT hc1] with r hr
          exact h_at_r r hr.1 hr.2)
      -- Add `h_at_1 + s * h_at_c` and note `w j ^ 2 * (1 + s * q^(-j)) = w j`!
      have hw_id : ∀ j : ℕ, w j ^ 2 * (1 + s * q ^ (-(j : ℤ))) = w j := by
        intro j
        dsimp only [w]
        have hqj : q ^ j ≠ 0 := (pow_pos hq0 j).ne'
        have hden : q ^ j + s ≠ 0 := (add_pos (pow_pos hq0 j) hs).ne'
        rw [zpow_neg, zpow_natCast]
        field_simp [hqj, hden]
      have hcomb := add_le_add h_at_1 (mul_le_mul_of_nonneg_left h_at_c hs.le)
      have hL_eq : (∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2) +
          s * ∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * q ^ (-(j : ℤ)) =
          ∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * (1 + s * q ^ (-(j : ℤ))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hR_eq : (∑ j ∈ Finset.range N, ‖taylorCoeff f j‖ ^ 2 * w j ^ 2) +
          s * ∑ j ∈ Finset.range N, (‖taylorCoeff f j‖ ^ 2 * w j ^ 2) * q ^ (-(j : ℤ)) = Sa := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        dsimp only [Sa]
        refine Finset.sum_congr rfl fun j _ => by
          calc ‖taylorCoeff f j‖ ^ 2 * w j ^ 2 + s * (‖taylorCoeff f j‖ ^ 2 * w j ^ 2 * q ^ (-(j : ℤ)))
              = ‖taylorCoeff f j‖ ^ 2 * (w j ^ 2 * (1 + s * q ^ (-(j : ℤ)))) := by ring
            _ = ‖taylorCoeff f j‖ ^ 2 * w j := by rw [hw_id j]
      linarith
    -- Step C: Adjoint pairing identity on `r₀`:
    -- `(Sa : ℂ) = ∑' j : ℕ, taylorCoeff g j * Gc (-j)`!
    have hpair_f : (Sa : ℂ) = (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            F ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      -- Expand `F` as finite sum and use `fourierCoeffOn_circle`!
      have h_inner : ∀ θ : ℝ,
          f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            F ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          ∑ j ∈ Finset.range N, (conj (taylorCoeff f j) * (w j : ℂ) * (r₀ : ℂ) ^ (-(j : ℤ))) *
            (fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
              f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
        intro θ
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, fourier_coe_apply]
        have h2piC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
        have hzpow : ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-(j : ℤ)) =
            (r₀ : ℂ) ^ (-(j : ℤ)) * Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-(j : ℤ)) * ↑θ / ↑(2 * Real.pi)) := by
          rw [mul_zpow, ← Complex.exp_int_mul]
          congr 1; push_cast; field_simp [h2piC]
        rw [hzpow]; ring
      rw [intervalIntegral.integral_congr fun θ _ => h_inner θ]
      -- Swap finite sum and integral:
      have hsum_int : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑ j ∈ Finset.range N, (conj (taylorCoeff f j) * (w j : ℂ) * (r₀ : ℂ) ^ (-(j : ℤ))) *
            (fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
              f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
          ∑ j ∈ Finset.range N, (conj (taylorCoeff f j) * (w j : ℂ) * (r₀ : ℂ) ^ (-(j : ℤ))) *
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
        -- Use induction on `Finset.range N`:
        have hcont_j : ∀ j : ℕ, Continuous fun θ : ℝ =>
            (conj (taylorCoeff f j) * (w j : ℂ) * (r₀ : ℂ) ^ (-(j : ℤ))) *
              (fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
          intro j
          have hf_c : Continuous fun θ : ℝ => f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
            hf.continuousOn.comp_continuous (by fun_prop) fun θ => by
              have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
                rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
              simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hr₀_pos, hr₀_hi]
          have hfour_c : Continuous fun θ : ℝ => fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) :=
            (fourier (-(j : ℤ))).continuous.comp (AddCircle.continuous_mk' _)
          exact continuous_const.mul (hfour_c.smul hf_c)
        have h_gen : ∀ s0 : Finset ℕ,
            (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j ∈ s0,
              (conj (taylorCoeff f j) * (w j : ℂ) * (r₀ : ℂ) ^ (-(j : ℤ))) *
                (fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                  f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
            ∑ j ∈ s0, ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (conj (taylorCoeff f j) * (w j : ℂ) * (r₀ : ℂ) ^ (-(j : ℤ))) *
                (fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                  f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
          intro s0
          induction s0 using Finset.induction with
          | empty => simp
          | @insert j s0 hj ih =>
            have h1 : IntervalIntegrable _ volume 0 (2 * Real.pi) := (hcont_j j).intervalIntegrable 0 (2 * Real.pi)
            have h2 : IntervalIntegrable (fun θ => ∑ i ∈ s0,
                (conj (taylorCoeff f i) * (w i : ℂ) * (r₀ : ℂ) ^ (-(i : ℤ))) *
                  (fourier (-(i : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                    f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) volume 0 (2 * Real.pi) := by
              have h := IntervalIntegrable.sum (μ := volume) s0 fun i _ => (hcont_j i).intervalIntegrable 0 (2 * Real.pi)
              convert h using 1; ext θ; simp
            have hf_eq : (fun θ : ℝ => ∑ i ∈ insert j s0,
                (conj (taylorCoeff f i) * (w i : ℂ) * (r₀ : ℂ) ^ (-(i : ℤ))) *
                  (fourier (-(i : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                    f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
                fun θ : ℝ => (conj (taylorCoeff f j) * (w j : ℂ) * (r₀ : ℂ) ^ (-(j : ℤ))) *
                  (fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                    f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) +
                  ∑ i ∈ s0, (conj (taylorCoeff f i) * (w i : ℂ) * (r₀ : ℂ) ^ (-(i : ℤ))) *
                    (fourier (-(i : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                      f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
              ext θ; exact Finset.sum_insert hj
            rw [hf_eq, intervalIntegral.integral_add h1 h2, Finset.sum_insert hj, ih]
        rw [h_gen]
        refine Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
      rw [hsum_int, Finset.mul_sum]
      dsimp only [Sa]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfc := fourierCoeffOn_circle hf hr₀_pos.le hr₀_hi (j : ℤ)
      rw [fourierCoeffOn_eq_integral] at hfc
      simp only [sub_zero, one_div, Complex.real_smul, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hfc
      have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      have hnorm : conj (taylorCoeff f j) * taylorCoeff f j = (‖taylorCoeff f j‖ ^ 2 : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      calc (↑‖taylorCoeff f j‖ ^ 2 * ↑(w j) : ℂ)
          = (conj (taylorCoeff f j) * ↑(w j) * (r₀ : ℂ) ^ (-(j : ℤ))) *
              (taylorCoeff f j * (r₀ : ℂ) ^ j) := by
              rw [zpow_neg, zpow_natCast]
              have hrp : (r₀ : ℂ) ^ j ≠ 0 := pow_ne_zero j hr₀C
              calc (↑‖taylorCoeff f j‖ ^ 2 * ↑(w j) : ℂ)
                  = (conj (taylorCoeff f j) * taylorCoeff f j) * ↑(w j) * (((r₀ : ℂ) ^ j)⁻¹ * (r₀ : ℂ) ^ j) := by
                    rw [hnorm, inv_mul_cancel₀ hrp, mul_one]
                _ = conj (taylorCoeff f j) * ↑(w j) * ((r₀ : ℂ) ^ j)⁻¹ * (taylorCoeff f j * (r₀ : ℂ) ^ j) := by ring
        _ = (conj (taylorCoeff f j) * ↑(w j) * (r₀ : ℂ) ^ (-(j : ℤ))) *
              ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                  f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
              rw [← hfc]; congr 1; congr 1
              refine intervalIntegral.integral_congr fun θ _ => ?_
              simp only [smul_eq_mul, fourier_coe_apply, sub_zero]
        _ = (2 * ↑Real.pi)⁻¹ * (conj (taylorCoeff f j) * ↑(w j) * (r₀ : ℂ) ^ (-(j : ℤ)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi),
                fourier (-(j : ℤ)) (θ : AddCircle (2 * Real.pi)) •
                  f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by push_cast; ring
    have hpair_g : (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            F ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ∑' j : ℕ, taylorCoeff g j * Gc (-(j : ℤ)) := by
      -- Since `f * F = (ω * g) * F = g * G` on `|z| = r₀`, expand `g` as Taylor series and swap `∫` and `∑'`!
      have hfg : ∀ θ : ℝ,
          f ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            F ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
          ∑' j : ℕ, taylorCoeff g j *
            (G ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j) := by
        intro θ
        have hmem_a : (r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ annulus c := by
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [annulus, hn, abs_of_pos hr₀_pos, hr₀_lo, hr₀_hi]
        rw [hω_eq _ hmem_a]
        have heq1 : ω ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            g ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            F ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
            G ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            g ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by dsimp only [G]; ring
        rw [heq1, ← (hasSum_taylor_on_disk hg (annulus_subset_unitDisk hmem_a)).tsum_eq, ← tsum_mul_left]
        congr 1; ext j; ring
      rw [intervalIntegral.integral_congr fun θ _ => hfg θ, intervalIntegral.integral_of_le h2pi.le]
      let hterm : ℕ → ℝ → ℂ := fun j θ =>
        taylorCoeff g j * (G ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ j)
      have hG_cont : Continuous fun θ : ℝ => G ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) :=
        hG_diff.continuousOn.comp_continuous (by fun_prop) fun θ => by
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [annulus, hn, abs_of_pos hr₀_pos, hr₀_lo, hr₀_hi]
      obtain ⟨MG, hMG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
        hG_cont.continuousOn
      have hswap : (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' j : ℕ, hterm j θ) =
          ∑' j : ℕ, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), hterm j θ := by
        refine MeasureTheory.integral_tsum (fun j => (by
          have : Continuous (hterm j) := continuous_const.mul (hG_cont.mul (by fun_prop))
          exact this.aestronglyMeasurable)) ?_
        have hle : ∀ j, (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖hterm j θ‖ₑ) ≤
            ENNReal.ofReal (2 * Real.pi * max MG 0) * ENNReal.ofReal (‖taylorCoeff g j‖ * r₀ ^ j) := by
          intro j
          calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖hterm j θ‖ₑ
              ≤ ∫⁻ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (max MG 0 * (‖taylorCoeff g j‖ * r₀ ^ j)) := by
                refine setLIntegral_mono' measurableSet_Ioc fun θ hθ => ?_
                rw [← ofReal_norm]
                apply ENNReal.ofReal_le_ofReal
                dsimp only [hterm]
                have hzn : ‖(r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = r₀ := by
                  have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
                    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
                  rw [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
                rw [norm_mul, norm_mul, norm_pow, hzn]
                have hGbd := (hMG θ ⟨hθ.1.le, hθ.2⟩).trans (le_max_left MG 0)
                calc ‖taylorCoeff g j‖ * (‖G (↑r₀ * Complex.exp (Complex.I * ↑θ))‖ * r₀ ^ j)
                    ≤ ‖taylorCoeff g j‖ * (max MG 0 * r₀ ^ j) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGbd (pow_nonneg hr₀_pos.le j)) (norm_nonneg _)
                  _ = max MG 0 * (‖taylorCoeff g j‖ * r₀ ^ j) := by ring
            _ = ENNReal.ofReal (max MG 0 * (‖taylorCoeff g j‖ * r₀ ^ j)) * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
                setLIntegral_const _ _
            _ = ENNReal.ofReal (2 * Real.pi * max MG 0) * ENNReal.ofReal (‖taylorCoeff g j‖ * r₀ ^ j) := by
                rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (le_max_right MG 0),
                  ENNReal.ofReal_mul h2pi.le]; ring
        have hfin : (∑' j : ℕ, ENNReal.ofReal (2 * Real.pi * max MG 0) * ENNReal.ofReal (‖taylorCoeff g j‖ * r₀ ^ j)) ≠ ⊤ := by
          rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
            (fun j => mul_nonneg (norm_nonneg _) (pow_nonneg hr₀_pos.le j))
            (summable_norm_taylorCoeff_mul_pow hg hr₀_pos.le hr₀_hi)]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hfin (tsum_le_tsum hle)
      rw [hswap, ← tsum_mul_left]
      congr 1; ext j
      dsimp only [hterm, Gc]
      rw [← intervalIntegral.integral_of_le h2pi.le, intervalIntegral.integral_const_mul]
      simp only [neg_neg, zpow_natCast]
      ring
    -- Step D: Cauchy-Schwarz on `Sa = |∑' j, b_j * Gc (-j)| ≤ √Sb * √Sa`, hence `Sa ≤ Sb`!
    have hsum_abs : Summable (fun j : ℕ => ‖taylorCoeff g j * Gc (-(j : ℤ))‖) := by
      -- Bound `‖b_j * Gc (-j)‖ ≤ (1/2) * (‖b_j‖² * w j + ‖Gc (-j)‖² * (1 + s * q^(-j)))`!
      have hG_sum : Summable (fun j : ℕ => ‖Gc (-(j : ℤ))‖ ^ 2 * (1 + s * q ^ (-(j : ℤ)))) := by
        refine summable_of_sum_range_le (fun j => ?_) hBessel_G
        have : 0 < 1 + s * q ^ (-(j : ℤ)) := by positivity
        exact mul_nonneg (sq_nonneg _) this.le
      refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
        ((hb_w_sum.add hG_sum).mul_left (1 / 2))
      have hw_inv : (w j)⁻¹ = 1 + s * q ^ (-(j : ℤ)) := by
        dsimp only [w]
        have hqj : q ^ j ≠ 0 := (pow_pos hq0 j).ne'
        rw [inv_div, zpow_neg, zpow_natCast]
        field_simp [hqj]
      have hsq : 0 ≤ (‖taylorCoeff g j‖ * Real.sqrt (w j) - ‖Gc (-(j : ℤ))‖ / Real.sqrt (w j)) ^ 2 := sq_nonneg _
      have hsw : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos j)).ne'
      have hmul : (‖taylorCoeff g j‖ * Real.sqrt (w j)) * (‖Gc (-(j : ℤ))‖ / Real.sqrt (w j)) =
          ‖taylorCoeff g j * Gc (-(j : ℤ))‖ := by
        rw [mul_assoc, mul_div_cancel₀ _ hsw, ← norm_mul]
      have h1 : (‖taylorCoeff g j‖ * Real.sqrt (w j)) ^ 2 = ‖taylorCoeff g j‖ ^ 2 * w j := by
        rw [mul_pow, Real.sq_sqrt (hw_pos j).le]
      have h2 : (‖Gc (-(j : ℤ))‖ / Real.sqrt (w j)) ^ 2 = ‖Gc (-(j : ℤ))‖ ^ 2 * (1 + s * q ^ (-(j : ℤ))) := by
        rw [div_pow, Real.sq_sqrt (hw_pos j).le, div_eq_mul_inv, hw_inv]
      nlinarith
    have hSa_le_sqrt : Sa ≤ Real.sqrt Sb * Real.sqrt Sa := by
      have h1 : Sa = ‖(Sa : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSa_nn]
      conv_lhs => rw [h1, hpair_f, hpair_g]
      have hnorm_le : ‖∑' j : ℕ, taylorCoeff g j * Gc (-(j : ℤ))‖ ≤
          ∑' j : ℕ, ‖taylorCoeff g j * Gc (-(j : ℤ))‖ :=
        norm_tsum_le_tsum_norm hsum_abs
      refine hnorm_le.trans ?_
      refine hsum_abs.tsum_le_of_sum_le fun sM => ?_
      obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range sM
      have hsubM : (∑ j ∈ sM, ‖taylorCoeff g j * Gc (-(j : ℤ))‖) ≤
          ∑ j ∈ Finset.range M, ‖taylorCoeff g j * Gc (-(j : ℤ))‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hM fun j _ _ => norm_nonneg _
      refine hsubM.trans ?_
      -- Finite Cauchy-Schwarz via `Finset.sum_mul_sq_le_sq_mul_sq`:
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
        (fun j => ‖taylorCoeff g j‖ * Real.sqrt (w j))
        (fun j => ‖Gc (-(j : ℤ))‖ / Real.sqrt (w j))
      have hL : (∑ j ∈ Finset.range M, (‖taylorCoeff g j‖ * Real.sqrt (w j)) *
          (‖Gc (-(j : ℤ))‖ / Real.sqrt (w j))) =
          ∑ j ∈ Finset.range M, ‖taylorCoeff g j * Gc (-(j : ℤ))‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsw : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos j)).ne'
        rw [mul_assoc, mul_div_cancel₀ _ hsw, ← norm_mul]
      have hR1 : (∑ j ∈ Finset.range M, (‖taylorCoeff g j‖ * Real.sqrt (w j)) ^ 2) ≤ Sb := by
        calc ∑ j ∈ Finset.range M, (‖taylorCoeff g j‖ * Real.sqrt (w j)) ^ 2
            = ∑ j ∈ Finset.range M, ‖taylorCoeff g j‖ ^ 2 * w j :=
              Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hw_pos j).le]
          _ ≤ Sb := hb_w_sum.sum_le_tsum _ fun j _ => mul_nonneg (sq_nonneg _) (hw_pos j).le
      have hR2 : (∑ j ∈ Finset.range M, (‖Gc (-(j : ℤ))‖ / Real.sqrt (w j)) ^ 2) ≤ Sa := by
        have heq : (∑ j ∈ Finset.range M, (‖Gc (-(j : ℤ))‖ / Real.sqrt (w j)) ^ 2) =
            ∑ j ∈ Finset.range M, ‖Gc (-(j : ℤ))‖ ^ 2 * (1 + s * q ^ (-(j : ℤ))) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hw_inv : (w j)⁻¹ = 1 + s * q ^ (-(j : ℤ)) := by
            dsimp only [w]
            have hqj : q ^ j ≠ 0 := (pow_pos hq0 j).ne'
            rw [inv_div, zpow_neg, zpow_natCast]; field_simp [hqj]
          rw [div_pow, Real.sq_sqrt (hw_pos j).le, div_eq_mul_inv, hw_inv]
        rw [heq]
        exact hBessel_G M
      have hsq_le : (∑ j ∈ Finset.range M, ‖taylorCoeff g j * Gc (-(j : ℤ))‖) ^ 2 ≤ Sb * Sa := by
        rw [← hL]
        exact hcs.trans (mul_le_mul hR1 hR2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hSb_nn)
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range M, ‖taylorCoeff g j * Gc (-(j : ℤ))‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      calc ∑ j ∈ Finset.range M, ‖taylorCoeff g j * Gc (-(j : ℤ))‖
          = Real.sqrt ((∑ j ∈ Finset.range M, ‖taylorCoeff g j * Gc (-(j : ℤ))‖) ^ 2) :=
            (Real.sqrt_sq hsum_nn).symm
        _ ≤ Real.sqrt (Sb * Sa) := Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt Sb * Real.sqrt Sa := Real.sqrt_mul hSb_nn Sa
    -- From `Sa ≤ √Sb * √Sa` and `0 ≤ Sa`, conclude `Sa ≤ Sb`!
    by_cases hSa0 : Sa = 0
    · linarith
    · have hSa_pos : 0 < Sa := lt_of_le_of_ne hSa_nn (Ne.symm hSa0)
      have hsqrt_pos : 0 < Real.sqrt Sa := Real.sqrt_pos.mpr hSa_pos
      have h1 : Real.sqrt Sa * Real.sqrt Sa ≤ Real.sqrt Sb * Real.sqrt Sa := by
        rwa [Real.mul_self_sqrt hSa_nn]
      have h2 : Real.sqrt Sa ≤ Real.sqrt Sb := le_of_mul_le_mul_right h1 hsqrt_pos
      calc Sa = Real.sqrt Sa ^ 2 := (Real.sq_sqrt hSa_nn).symm
        _ ≤ Real.sqrt Sb ^ 2 := pow_le_pow_left₀ hsqrt_pos.le h2 2
        _ = Sb := Real.sq_sqrt hSb_nn
  · -- Case `g ≡ 0` on `unitDisk`: then `f ≡ 0` on `annulus c`, hence `f ≡ 0` on `unitDisk`, so `a_k = 0`!
    push Not at hg0
    have hf0_ann : ∀ z ∈ annulus c, f z = 0 := by
      intro z hz
      have h1 := hdom z hz
      rw [hg0 z (annulus_subset_unitDisk hz), norm_zero] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    have hf0_disk : Set.EqOn f 0 unitDisk := by
      have hf_ana : AnalyticOnNhd ℂ f unitDisk := hf.analyticOnNhd Metric.isOpen_ball
      have hpre : IsPreconnected unitDisk := (convex_ball (0 : ℂ) 1).isPreconnected
      set r₀ : ℝ := (c + 1) / 2
      have hr₀_mem : (r₀ : ℂ) ∈ annulus c := by
        have hpos : 0 < r₀ := by dsimp only [r₀]; linarith
        simp [annulus, abs_of_pos hpos, show c < r₀ by dsimp only [r₀]; linarith,
          show r₀ < 1 by dsimp only [r₀]; linarith]
      rcases hf_ana.eqOn_zero_or_eventually_ne_zero_of_preconnected hpre with hzero | hne
      · exact hzero
      · exfalso
        have hne₀ : ∀ᶠ w in 𝓝[≠] (r₀ : ℂ), f w ≠ 0 := by
          have hdisj := Filter.disjoint_principal_right.mp ((mem_codiscreteWithin.mp hne) (r₀ : ℂ) (annulus_subset_unitDisk hr₀_mem))
          filter_upwards [hdisj, nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (annulus_subset_unitDisk hr₀_mem))] with w hw1 hw2
          by_contra h0
          exact hw1 ⟨hw2, by simpa using h0⟩
        have hev : ∀ᶠ w in 𝓝[≠] (r₀ : ℂ), f w = 0 := by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_annulus c).mem_nhds hr₀_mem)] with w hw
          exact hf0_ann w hw
        have hbot : ∀ᶠ w in 𝓝[≠] (r₀ : ℂ), False := by
          filter_upwards [hne₀, hev] with w h1 h2
          exact h1 h2
        rw [eventually_false_iff_eq_bot] at hbot
        have hnb : NeBot (𝓝[≠] (r₀ : ℂ)) := inferInstance
        exact NeBot.ne hnb hbot
    have ha0 : ∀ k : ℕ, taylorCoeff f k = 0 := by
      intro k
      unfold taylorCoeff
      have h0 : iteratedDeriv k f 0 = iteratedDeriv k (0 : ℂ → ℂ) 0 := by
        refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
        exact hf0_disk hz
      simp [h0]
    simp [ha0]
    exact tsum_nonneg fun j => mul_nonneg (sq_nonneg _) (hw_pos j).le

end Korenblum68a
