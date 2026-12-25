module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Korenblum68a.CircleShared
public import Korenblum68a.ThetaProduct
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Sharp Annulus Circle Estimate via Theta Functions (Wikström 2026, Section 4 & Lemma 6.1)

Proves:
1. Elementary annulus Cauchy theorem (`annulus_cauchy_eq`) and simple-pole residue theorem
   (`annulus_simple_pole`) via radial differentiation under the integral sign and angular FTC.
2. Self-contained elementary proof of Schuster's upper bound (`schuster_upper_bound`) on the
   annulus Möbius pseudodistance `c_A*(ρ, ρu)` using the single-valued 2-zero inner function
   `A(z)` and its signed boundary dual `Q(z)`.
3. The two theta identities (Wikström 2026, Lemma 4.2) via Laurent coefficients and the
   functional equation `F(q z) = (q z²)⁻¹ F(z)`, plus closed forms on a circle (Lemma 4.3).
4. The chord inequality (Lemma 4.4) and sharp circle estimate (`circle_estimate_theta`,
   Proposition 4.6) plugged directly into `CircleShared.circle_estimate_of_chord_bound`.
5. The terminal-interval linear lower bound `one_sub_betaTheta_ge_linear` (Lemma 6.1).
-/

open MeasureTheory Filter Topology
open scoped Real BigOperators ComplexConjugate

@[expose] public section

namespace Korenblum68a

/-! ### 1. Elementary Annulus Cauchy Theorem & Simple-Pole Residue -/

/-- `∮_{|z|=r₂} F(z) dz = ∮_{|z|=r₁} F(z) dz` for `F` holomorphic on an open neighborhood of
the closed annulus `r₁ ≤ ‖z‖ ≤ r₂` (`0 < r₁ ≤ r₂`). -/
theorem annulus_cauchy_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    {F : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ → z ∈ U)
    (hF : DifferentiableOn ℂ F U) :
    (∮ z in C(0, r₂), F z) = (∮ z in C(0, r₁), F z) := by
  set e : ℝ → ℂ := fun θ => Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ∀ θ : ℝ, ‖e θ‖ = 1 := fun θ => by
    dsimp only [e]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have he_cont : Continuous e := by dsimp only [e]; fun_prop
  have he_deriv : ∀ θ : ℝ, HasDerivAt e (Complex.I * e θ) θ := fun θ => by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul Complex.I
    simpa [e, mul_comm] using h1.cexp
  set G : ℝ → ℝ → ℂ := fun r θ => F ((r : ℂ) * e θ) * ((r : ℂ) * e θ)
  have hcir : ∀ r : ℝ, ∮ z in C(0, r), F z = Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), G r θ := by
    intro r
    rw [circleIntegral]
    simp only [zero_add, circleMap, deriv_circleMap, G]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [e]
    rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
    ring
  rw [hcir r₂, hcir r₁]
  congr 1
  set H : ℝ → ℂ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), G r θ
  suffices hH : ∀ r ∈ Set.Icc r₁ r₂, HasDerivAt H 0 r by
    -- Use `norm_sub_le` / mean value theorem on [r₁, r₂].
    by_cases heq : r₁ = r₂
    · subst heq; rfl
    · refine Convex.is_const_of_fderivWithin_eq_zero (convex_Icc r₁ r₂)
        (fun r hr => (hH r hr).differentiableAt.differentiableWithinAt) ?_
        ⟨hle, le_rfl⟩ ⟨le_rfl, hle⟩
      intro r hr
      rw [fderivWithin_eq_fderiv (uniqueDiffWithinAt_convex (convex_Icc r₁ r₂) ?_ (subset_closure hr)) (hH r hr).differentiableAt]
      · simp [(hH r hr).hasFDerivAt.fderiv]
      · exact ⟨(r₁ + r₂) / 2, by rw [interior_Icc]; constructor <;> linarith [lt_of_le_of_ne hle heq]⟩
  intro r hr
  have hr_pos : 0 < r := hr₁.trans_le hr.1
  have hK_cpt : IsCompact (Metric.sphere (0 : ℂ) r) := isCompact_sphere 0 r
  have hK_sub : Metric.sphere (0 : ℂ) r ⊆ U := fun z hz =>
    hsub z (by have h := hz; simp only [Metric.mem_sphere, dist_zero_right] at h; linarith [hr.1])
      (by have h := hz; simp only [Metric.mem_sphere, dist_zero_right] at h; linarith [hr.2])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK_cpt.exists_thickening_subset_open hU hK_sub
  set ε : ℝ := min (δ / 2) (r / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos hr_pos)
  set K_ann : Set ℂ := Metric.closedBall 0 (r + ε) \ Metric.ball 0 (r - ε)
  have hKann_cpt : IsCompact K_ann :=
    (isCompact_closedBall 0 (r + ε)).diff Metric.isOpen_ball
  have hKann_sub : K_ann ⊆ U := by
    intro z hz
    have hhi : ‖z‖ ≤ r + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
    have hlo : r - ε ≤ ‖z‖ := by
      have : ¬ ‖z‖ < r - ε := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      linarith
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (by
      have : ε ≤ r / 2 := min_le_right _ _
      linarith)
    refine hδ_sub (Metric.mem_thickening_iff.mpr ⟨(r / ‖z‖ : ℝ) • z, ?_, ?_⟩)
    · simp only [Metric.mem_sphere, dist_zero_right, norm_smul]
      rw [Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ (norm_pos_iff.mpr hz_ne).ne']
    · rw [dist_eq_norm, show z - (r / ‖z‖ : ℝ) • z = (1 - r / ‖z‖) • z by
          rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs]
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
      rw [show |1 - r / ‖z‖| * ‖z‖ = |‖z‖ - r| by
          rw [show (1 - r / ‖z‖) = (‖z‖ - r) / ‖z‖ by field_simp [hnz.ne'],
            abs_div, abs_of_pos hnz, div_mul_cancel₀ _ hnz.ne']]
      have : ε ≤ δ / 2 := min_le_left _ _
      have habs : |‖z‖ - r| ≤ ε := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have hmem_K : ∀ s ∈ Metric.ball r ε, ∀ θ : ℝ, (s : ℂ) * e θ ∈ K_ann := by
    intro s hs θ
    have hs_abs : |s - r| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs_pos : 0 < s := by
      have : ε ≤ r / 2 := min_le_right _ _
      linarith [(abs_lt.mp hs_abs).1]
    have hnorm : ‖(s : ℂ) * e θ‖ = s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, he_norm θ, mul_one]
    refine ⟨?_, ?_⟩
    · simp only [Metric.mem_closedBall, dist_zero_right, hnorm]; linarith [(abs_lt.mp hs_abs).2]
    · simp only [Metric.mem_ball, dist_zero_right, hnorm, not_lt]; linarith [(abs_lt.mp hs_abs).1]
  have hF_cont : ContinuousOn F K_ann := (hF.mono hKann_sub).continuousOn
  have hF'_cont : ContinuousOn (deriv F) K_ann :=
    (hF.deriv hU).continuousOn.mono hKann_sub
  obtain ⟨MF, hMF⟩ := hKann_cpt.exists_bound_of_continuousOn hF_cont
  obtain ⟨MD, hMD⟩ := hKann_cpt.exists_bound_of_continuousOn hF'_cont
  set G' : ℝ → ℝ → ℂ := fun s θ => (deriv F ((s : ℂ) * e θ) * ((s : ℂ) * e θ) + F ((s : ℂ) * e θ)) * e θ
  have hG_cont : ∀ s ∈ Metric.ball r ε, Continuous (G s) := by
    intro s hs
    have hc_z : Continuous (fun θ : ℝ => (s : ℂ) * e θ) := continuous_const.mul he_cont
    have hc_F : Continuous (fun θ : ℝ => F ((s : ℂ) * e θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ContinuousAt.comp (g := F) (f := fun t : ℝ => (s : ℂ) * e t)
          (hF.differentiableAt (hU.mem_nhds (hKann_sub (hmem_K s hs θ)))).continuousAt hc_z.continuousAt
    exact hc_F.mul hc_z
  have hG'_cont : ∀ s ∈ Metric.ball r ε, Continuous (G' s) := by
    intro s hs
    have hc_z : Continuous (fun θ : ℝ => (s : ℂ) * e θ) := continuous_const.mul he_cont
    have hc_F : Continuous (fun θ : ℝ => F ((s : ℂ) * e θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ContinuousAt.comp (g := F) (f := fun t : ℝ => (s : ℂ) * e t)
          (hF.differentiableAt (hU.mem_nhds (hKann_sub (hmem_K s hs θ)))).continuousAt hc_z.continuousAt
    have hc_D : Continuous (fun θ : ℝ => deriv F ((s : ℂ) * e θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ContinuousAt.comp (g := deriv F) (f := fun t : ℝ => (s : ℂ) * e t)
          ((hF.deriv hU).differentiableAt (hU.mem_nhds (hKann_sub (hmem_K s hs θ)))).continuousAt hc_z.continuousAt
    exact ((hc_D.mul hc_z).add hc_F).mul he_cont
  have hbound_val : ∀ s ∈ Metric.ball r ε, ∀ θ : ℝ, ‖G' s θ‖ ≤ MD * (r + ε) + MF := by
    intro s hs θ
    have hm := hmem_K s hs θ
    have hs_le : ‖(s : ℂ) * e θ‖ ≤ r + ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hm.1
    dsimp only [G']
    rw [norm_mul, he_norm θ, mul_one]
    calc ‖deriv F ((s : ℂ) * e θ) * ((s : ℂ) * e θ) + F ((s : ℂ) * e θ)‖
        ≤ ‖deriv F ((s : ℂ) * e θ) * ((s : ℂ) * e θ)‖ + ‖F ((s : ℂ) * e θ)‖ := norm_add_le _ _
      _ = ‖deriv F ((s : ℂ) * e θ)‖ * ‖(s : ℂ) * e θ‖ + ‖F ((s : ℂ) * e θ)‖ := by rw [norm_mul]
      _ ≤ MD * (r + ε) + MF := by
          have h1 := hMD _ hm
          have h2 := hMF _ hm
          have hMD0 : 0 ≤ MD := (norm_nonneg _).trans h1
          nlinarith [norm_nonneg ((s : ℂ) * e θ)]
  have hG_deriv : ∀ s ∈ Metric.ball r ε, ∀ θ : ℝ, HasDerivAt (fun u : ℝ => G u θ) (G' s θ) s := by
    intro s hs θ
    have hmemU : (s : ℂ) * e θ ∈ U := hKann_sub (hmem_K s hs θ)
    have hz : HasDerivAt (fun u : ℝ => (u : ℂ) * e θ) (e θ) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (e θ)
    have hFz : HasDerivAt (fun u : ℝ => F ((u : ℂ) * e θ)) (deriv F ((s : ℂ) * e θ) * e θ) s := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using
        (hF.differentiableAt (hU.mem_nhds hmemU)).hasDerivAt.scomp s hz
    convert hFz.mul hz using 1
    dsimp only [G']; ring
  have hH_deriv : HasDerivAt H (∫ θ in (0 : ℝ)..(2 * Real.pi), G' r θ) r := by
    have h_eq : H = fun s => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G s θ := by
      ext s; exact intervalIntegral.integral_of_le (by positivity)
    have h_rhs : (∫ θ in (0 : ℝ)..(2 * Real.pi), G' r θ) =
        ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), G' r θ :=
      intervalIntegral.integral_of_le (by positivity)
    rw [h_eq, h_rhs]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball r ε)
      (bound := fun _ : ℝ => MD * (r + ε) + MF)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)) ?_ ?_ ?_ ?_ ?_ ?_).2
    · filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)] with s hs
      exact (hG_cont s hs).aestronglyMeasurable
    · exact (hG_cont r (Metric.mem_ball_self hε_pos)).integrableOn_Ioc
    · exact (hG'_cont r (Metric.mem_ball_self hε_pos)).aestronglyMeasurable
    · exact Eventually.of_forall fun θ s hs => hbound_val s hs θ
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · exact Eventually.of_forall fun θ s hs => hG_deriv s hs θ
  have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), G' r θ = 0 := by
    have hdθ : ∀ θ : ℝ, HasDerivAt (G r) (Complex.I * (r : ℂ) * G' r θ) θ := by
      intro θ
      have hmemU : (r : ℂ) * e θ ∈ U := hKann_sub (hmem_K r (Metric.mem_ball_self hε_pos) θ)
      have hz : HasDerivAt (fun t : ℝ => (r : ℂ) * e t) ((r : ℂ) * (Complex.I * e θ)) θ :=
        (he_deriv θ).const_mul (r : ℂ)
      have hFz : HasDerivAt (fun t : ℝ => F ((r : ℂ) * e t))
          (deriv F ((r : ℂ) * e θ) * ((r : ℂ) * (Complex.I * e θ))) θ := by
        simpa [Function.comp_def, smul_eq_mul, mul_comm] using
          (hF.differentiableAt (hU.mem_nhds hmemU)).hasDerivAt.scomp θ hz
      convert hFz.mul hz using 1
      dsimp only [G']; ring
    have hcont' : Continuous (fun θ : ℝ => Complex.I * (r : ℂ) * G' r θ) :=
      continuous_const.mul (hG'_cont r (Metric.mem_ball_self hε_pos))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hdθ θ)
      (hcont'.intervalIntegrable 0 (2 * Real.pi))
    have hper : G r (2 * Real.pi) = G r 0 := by
      dsimp only [G, e]
      simp [mul_comm Complex.I, Complex.exp_two_pi_mul_I]
    rw [hper, sub_self, intervalIntegral.integral_const_mul] at hftc
    have hne : Complex.I * (r : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    exact (mul_eq_zero.mp hftc).resolve_left hne
  rwa [hint_zero] at hH_deriv

/-- Simple-pole residue theorem on an annulus: if `H` is holomorphic on an open neighborhood `U`
of `{r₁ ≤ ‖z‖ ≤ r₂}` and `r₁ < ‖w₀‖ < r₂`, then
`∮_{C(0, r₂)} H(z) / (z - w₀) dz - ∮_{C(0, r₁)} H(z) / (z - w₀) dz = 2πi * H(w₀)`. -/
theorem annulus_simple_pole {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {w₀ : ℂ}
    (hlo : r₁ < ‖w₀‖) (hhi : ‖w₀‖ < r₂)
    {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : ∀ z : ℂ, r₁ ≤ ‖z‖ → ‖z‖ ≤ r₂ → z ∈ U)
    (hH : DifferentiableOn ℂ H U) :
    (∮ z in C(0, r₂), H z / (z - w₀)) - (∮ z in C(0, r₁), H z / (z - w₀)) =
      2 * (Real.pi : ℂ) * Complex.I * H w₀ := by
  have hw₀U : w₀ ∈ U := hsub w₀ hlo.le hhi.le
  have hds_diff : DifferentiableOn ℂ (dslope H w₀) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds hw₀U)).mpr hH
  have hsplit : ∀ {r : ℝ}, r₁ ≤ r → r ≤ r₂ → (r ≠ ‖w₀‖) →
      (∮ z in C(0, r), H z / (z - w₀)) =
        (∮ z in C(0, r), dslope H w₀ z) + H w₀ * (∮ z in C(0, r), (z - w₀)⁻¹) := by
    intro r hr_lo hr_hi hr_ne
    have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) r,
        H z / (z - w₀) = dslope H w₀ z + H w₀ * (z - w₀)⁻¹ := by
      intro z hz
      have hne : z ≠ w₀ := by
        intro heq; subst heq; simp only [Metric.mem_sphere, dist_zero_right] at hz; exact hr_ne hz.symm
      rw [dslope_of_ne H hne, slope_def_field]
      have : z - w₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [this]; ring
    have hci1 : CircleIntegrable (dslope H w₀) 0 r := by
      refine ContinuousOn.circleIntegrable (hr₁.le.trans hr_lo) ?_
      exact (hds_diff.continuousOn.mono fun z hz => hsub z
        (by simp only [Metric.mem_sphere, dist_zero_right] at hz; linarith)
        (by simp only [Metric.mem_sphere, dist_zero_right] at hz; linarith))
    have hci2 : CircleIntegrable (fun z : ℂ => H w₀ * (z - w₀)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable (hr₁.le.trans hr_lo) ?_
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
      intro z hz
      have hne : z ≠ w₀ := by
        intro heq; subst heq; simp only [Metric.mem_sphere, dist_zero_right] at hz; exact hr_ne hz.symm
      exact sub_ne_zero.mpr hne
    rw [circleIntegral.integral_congr (hr₁.le.trans hr_lo) hpt,
      circleIntegral.integral_add hci1 hci2, circleIntegral.integral_const_mul]
  have h1 := hsplit (hlo.trans hhi).le le_rfl hhi.ne'
  have h2 := hsplit le_rfl (hlo.trans hhi).le hlo.ne
  have hds_eq : (∮ z in C(0, r₂), dslope H w₀ z) = (∮ z in C(0, r₁), dslope H w₀ z) :=
    annulus_cauchy_eq hr₁ (hlo.trans hhi).le hU hsub hds_diff
  have hp2 : (∮ z in C(0, r₂), (z - w₀)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa [Metric.mem_ball, dist_zero_right] using hhi)
  have hp1 : (∮ z in C(0, r₁), (z - w₀)⁻¹) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr₁.le
      Set.countable_empty ?_ ?_
    · refine ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
      intro z hz
      have hnz : ‖z‖ ≤ r₁ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact sub_ne_zero.mpr fun heq => by
        have := congrArg norm heq; simp only [id_eq] at this; linarith
    · intro z hz
      have hnz : ‖z‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
      have hne : z - w₀ ≠ 0 := sub_ne_zero.mpr fun heq => by
        have := congrArg norm heq; linarith
      exact (differentiableAt_id.sub (differentiableAt_const w₀)).inv hne
  rw [h1, h2, hds_eq, hp2, hp1]
  ring

/-! ### 2. Theta Reflection Identities & Schuster's Upper Bound -/

lemma thetaE_q_div {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ} (hw : w ≠ 0) :
    thetaE q ((q : ℂ) / w) = thetaE q w := by
  rw [div_eq_mul_inv, thetaE_mul_q hq0 hq1 (inv_ne_zero hw), thetaE_inv hw]
  field_simp [hw]

lemma thetaE_neg_one_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < (thetaE q (-1)).re ∧ thetaE q (-1) = ((thetaE q (-1)).re : ℂ) := by
  have hreal : ∀ x : ℝ, 0 < x → 0 < (thetaE q (-(x : ℂ))).re ∧
      thetaE q (-(x : ℂ)) = ((thetaE q (-(x : ℂ))).re : ℂ) := by
    intro x hx
    have hP_pos : ∀ y : ℝ, 0 < y → 0 < (thetaP q (-(y : ℂ))).re ∧
        thetaP q (-(y : ℂ)) = ((thetaP q (-(y : ℂ))).re : ℂ) := by
      intro y hy
      have hlim := thetaP_tendsto_partial hq0.le hq1 (-(y : ℂ))
      have hreal_t : ∀ N : ℕ, ∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * -(y : ℂ)) =
          ((∏ n ∈ Finset.range N, (1 + q ^ (n + 1) * y) : ℝ) : ℂ) := by
        intro N; push_cast; refine Finset.prod_congr rfl fun n _ => by ring
      have hge1 : ∀ N : ℕ, (1 : ℝ) ≤ ∏ n ∈ Finset.range N, (1 + q ^ (n + 1) * y) := fun N =>
        Finset.one_le_prod₀ fun n _ => by linarith [mul_nonneg (pow_nonneg hq0.le (n + 1)) hy.le]
      have him0 : (thetaP q (-(y : ℂ))).im = 0 := by
        have hl := (Complex.continuous_im.tendsto (thetaP q (-(y : ℂ)))).comp hlim
        exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun N => by
          dsimp only [Function.comp_def]; rw [hreal_t N, Complex.ofReal_im])
      have hre1 : 1 ≤ (thetaP q (-(y : ℂ))).re := by
        have hl := (Complex.continuous_re.tendsto (thetaP q (-(y : ℂ)))).comp hlim
        exact ge_of_tendsto hl (Eventually.of_forall fun N => by
          dsimp only [Function.comp_def]; rw [hreal_t N, Complex.ofReal_re]; exact hge1 N)
      exact ⟨by linarith, Complex.ext rfl (by simp [him0])⟩
    obtain ⟨hp1, h1eq⟩ := hP_pos x hx
    obtain ⟨hp2, h2eq⟩ := hP_pos x⁻¹ (inv_pos.mpr hx)
    have hE : thetaE q (-(x : ℂ)) =
        (((1 + x) * (thetaP q (-(x : ℂ))).re * (thetaP q (-((x⁻¹ : ℝ) : ℂ))).re : ℝ) : ℂ) := by
      unfold thetaE
      rw [show (-(x : ℂ))⁻¹ = -((x⁻¹ : ℝ) : ℂ) by push_cast; simp, h1eq, h2eq]
      simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
      ring
    rw [hE, Complex.ofReal_re]
    have h1x : 0 < 1 + x := by linarith
    exact ⟨mul_pos (mul_pos h1x hp1) hp2, rfl⟩
  simpa using hreal 1 zero_lt_one

lemma thetaE_neg_real_pos {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    0 < (thetaE q (-(x : ℂ))).re ∧ thetaE q (-(x : ℂ)) = ((thetaE q (-(x : ℂ))).re : ℂ) := by
  have hP_pos : ∀ y : ℝ, 0 < y → 0 < (thetaP q (-(y : ℂ))).re ∧
      thetaP q (-(y : ℂ)) = ((thetaP q (-(y : ℂ))).re : ℂ) := by
    intro y hy
    have hlim := thetaP_tendsto_partial hq0.le hq1 (-(y : ℂ))
    have hreal_t : ∀ N : ℕ, ∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * -(y : ℂ)) =
        ((∏ n ∈ Finset.range N, (1 + q ^ (n + 1) * y) : ℝ) : ℂ) := by
      intro N; push_cast; refine Finset.prod_congr rfl fun n _ => by ring
    have hge1 : ∀ N : ℕ, (1 : ℝ) ≤ ∏ n ∈ Finset.range N, (1 + q ^ (n + 1) * y) := fun N =>
      Finset.one_le_prod₀ fun n _ => by linarith [mul_nonneg (pow_nonneg hq0.le (n + 1)) hy.le]
    have him0 : (thetaP q (-(y : ℂ))).im = 0 := by
      have hl := (Complex.continuous_im.tendsto (thetaP q (-(y : ℂ)))).comp hlim
      exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun N => by
        dsimp only [Function.comp_def]; rw [hreal_t N, Complex.ofReal_im])
    have hre1 : 1 ≤ (thetaP q (-(y : ℂ))).re := by
      have hl := (Complex.continuous_re.tendsto (thetaP q (-(y : ℂ)))).comp hlim
      exact ge_of_tendsto hl (Eventually.of_forall fun N => by
        dsimp only [Function.comp_def]; rw [hreal_t N, Complex.ofReal_re]; exact hge1 N)
    exact ⟨by linarith, Complex.ext rfl (by simp [him0])⟩
  obtain ⟨hp1, h1eq⟩ := hP_pos x hx
  obtain ⟨hp2, h2eq⟩ := hP_pos x⁻¹ (inv_pos.mpr hx)
  have hE : thetaE q (-(x : ℂ)) =
      (((1 + x) * (thetaP q (-(x : ℂ))).re * (thetaP q (-((x⁻¹ : ℝ) : ℂ))).re : ℝ) : ℂ) := by
    unfold thetaE
    rw [show (-(x : ℂ))⁻¹ = -((x⁻¹ : ℝ) : ℂ) by push_cast; simp, h1eq, h2eq]
    simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    ring
  rw [hE, Complex.ofReal_re]
  have h1x : 0 < 1 + x := by linarith
  exact ⟨mul_pos (mul_pos h1x hp1) hp2, rfl⟩

lemma thetaP_real_pos {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx0 : 0 ≤ x) (hx1 : x < q⁻¹) :
    0 < (thetaP q (x : ℂ)).re ∧ thetaP q (x : ℂ) = ((thetaP q (x : ℂ)).re : ℂ) := by
  have hlim := thetaP_tendsto_partial hq0 hq1 (x : ℂ)
  have hreal_t : ∀ N : ℕ, ∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * (x : ℂ)) =
      ((∏ n ∈ Finset.range N, (1 - q ^ (n + 1) * x) : ℝ) : ℂ) := by
    intro N; push_cast; rfl
  have him0 : (thetaP q (x : ℂ)).im = 0 := by
    have hl := Complex.continuous_im.tendsto (thetaP q (x : ℂ)) |>.comp hlim
    exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun N => by
      dsimp only [Function.comp_def]; rw [hreal_t N, Complex.ofReal_im])
  have hfac_pos : ∀ n : ℕ, 0 < 1 - q ^ (n + 1) * x := fun n => by
    have hqn : q ^ (n + 1) ≤ q := by
      rw [pow_succ']; exact mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq1.le)
    by_cases hq_eq : q = 0
    · subst hq_eq; simp
    · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_eq)
      have : q * x < 1 := by
        calc q * x < q * q⁻¹ := mul_lt_mul_of_pos_left hx1 hqp
          _ = 1 := mul_inv_cancel₀ hqp.ne'
      nlinarith
  have hnn : 0 ≤ (thetaP q (x : ℂ)).re := by
    have hl := Complex.continuous_re.tendsto (thetaP q (x : ℂ)) |>.comp hlim
    exact ge_of_tendsto hl (Eventually.of_forall fun N => by
      dsimp only [Function.comp_def]; rw [hreal_t N, Complex.ofReal_re]
      exact Finset.prod_nonneg fun n _ => (hfac_pos n).le)
  have hne : thetaP q (x : ℂ) ≠ 0 := thetaP_ne_zero hq0 hq1 fun n heq => by
    have hre := congrArg Complex.re heq
    have : ((q : ℂ) ^ (n + 1) * (x : ℂ)).re = q ^ (n + 1) * x := by
      have : (q : ℂ) ^ (n + 1) * (x : ℂ) = ((q ^ (n + 1) * x : ℝ) : ℂ) := by push_cast; ring
      rw [this]; rfl
    rw [this, Complex.one_re] at hre
    linarith [hfac_pos n]
  have heq : thetaP q (x : ℂ) = ((thetaP q (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [him0])
  have hpos : 0 < (thetaP q (x : ℂ)).re := lt_of_le_of_ne hnn fun h0 => hne (by rw [heq, ← h0]; simp)
  exact ⟨hpos, heq⟩

lemma thetaE_real_pos_of_mem_Ioo {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx_lo : q < x) (hx_hi : x < 1) :
    0 < (thetaE q (x : ℂ)).re ∧ thetaE q (x : ℂ) = ((thetaE q (x : ℂ)).re : ℂ) := by
  have hx0 : 0 < x := hq0.trans hx_lo
  have h1 : x < q⁻¹ := hx_hi.trans ((one_lt_inv₀ hq0).mpr hq1)
  have h2 : x⁻¹ < q⁻¹ := inv_strictAnti₀ hq0 hx_lo
  obtain ⟨hp1, heq1⟩ := thetaP_real_pos hq0.le hq1 hx0.le h1
  obtain ⟨hp2, heq2⟩ := thetaP_real_pos hq0.le hq1 (inv_pos.mpr hx0).le h2
  have hE : thetaE q (x : ℂ) =
      (((1 - x) * (thetaP q (x : ℂ)).re * (thetaP q ((x⁻¹ : ℝ) : ℂ)).re : ℝ) : ℂ) := by
    unfold thetaE
    rw [show (x : ℂ)⁻¹ = ((x⁻¹ : ℝ) : ℂ) by push_cast; rfl, heq1, heq2]
    simp only [Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hE, Complex.ofReal_re]
  exact ⟨mul_pos (mul_pos (by linarith) hp1) hp2, rfl⟩

private lemma schuster_qa_norm_eq {c ρ q r : ℝ} (hc0 : 0 < c) (hr_pos : 0 < r)
    {w₀ p₂ z : ℂ} (hzn : ‖z‖ = r)
    (h1 : thetaE q (z / (ρ : ℂ)) ≠ 0) (h2 : thetaE q (z / w₀) ≠ 0)
    (h3 : thetaE q (conj w₀ * z) ≠ 0) (h4 : thetaE q ((ρ : ℂ) * z) ≠ 0)
    (h5 : thetaE q (conj p₂ * z) ≠ 0) (h6 : thetaE q (z / p₂) ≠ 0) :
    ‖-(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
        (thetaE q (z / w₀) * thetaE q (conj w₀ * z))‖ /
      ‖((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / p₂)) /
        (thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z))‖ =
      (r * ‖thetaE q ((ρ : ℂ) * z)‖ * ‖thetaE q (conj p₂ * z)‖ ^ 2) /
        (c * ‖thetaE q (z / (ρ : ℂ))‖ * ‖thetaE q (z / w₀)‖ * ‖thetaE q (conj w₀ * z)‖) := by
  simp only [norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, hzn]
  have n1 := norm_ne_zero_iff.mpr h1
  have n2 := norm_ne_zero_iff.mpr h2
  have n3 := norm_ne_zero_iff.mpr h3
  have n4 := norm_ne_zero_iff.mpr h4
  have n5 := norm_ne_zero_iff.mpr h5
  have n6 := norm_ne_zero_iff.mpr h6
  field_simp [hc0.ne', hr_pos.ne', n1, n2, n3, n4, n5, n6]

private lemma schuster_bdry_tendsto {c ρ ε₀ r₀ : ℝ} (hc0 : 0 < c) (hcr : c < ρ) (hr1 : ρ < 1)
    (hr₀ : r₀ = 1 ∨ r₀ = c) {Q A : ℂ → ℂ}
    (hQA_cont : ContinuousOn (fun z : ℂ => ‖Q z‖ / ‖A z‖)
      {z : ℂ | c ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ |‖z‖ - ρ| ≥ ε₀ ∧ |‖z‖ - c / ρ| ≥ ε₀})
    (hA_bdry : ∀ z : ℂ, ‖z‖ = r₀ → ‖A z‖ = 1)
    {s : ℝ → ℝ} (hs : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 r₀))
    (hsev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≤ s ε ∧ s ε ≤ 1 ∧ |s ε - ρ| ≥ ε₀ ∧ |s ε - c / ρ| ≥ ε₀)
    (hε₀_lt1 : ε₀ < 1 - ρ) (hε₀_lt2 : ε₀ < ρ - c) (hε₀_lt3 : ε₀ < 1 - c / ρ) (hε₀_lt4 : ε₀ < c / ρ - c) :
    Tendsto (fun ε : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖Q ((s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
      ‖A ((s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖Q ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)) := by
  set K : Set ℂ := {z : ℂ | c ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ |‖z‖ - ρ| ≥ ε₀ ∧ |‖z‖ - c / ρ| ≥ ε₀}
  have hK_cpt : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
      (fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2.1)
    exact (isClosed_le continuous_const continuous_norm).inter
      ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const ((continuous_norm.sub continuous_const).abs)).inter
          (isClosed_le continuous_const ((continuous_norm.sub continuous_const).abs))))
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hQA_cont
  have hr₀_pos : 0 < r₀ := by rcases hr₀ with rfl | rfl <;> linarith
  have hnorm_rot : ∀ (t : ℝ), 0 < t → ∀ θ : ℝ, ‖(t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = t :=
    fun t ht θ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hr₀_mem : ∀ θ : ℝ, (r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ K := by
    intro θ
    show c ≤ ‖(r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ∧
      ‖(r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 ∧
      |‖(r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - ρ| ≥ ε₀ ∧
      |‖(r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - c / ρ| ≥ ε₀
    rw [hnorm_rot r₀ hr₀_pos θ]
    have hρ0 : 0 < ρ := hc0.trans hcr
    have hcρ_hi : c / ρ < 1 := (div_lt_one hρ0).mpr hcr
    have hcρ_gt : c < c / ρ := by rw [lt_div_iff₀ hρ0]; nlinarith
    rcases hr₀ with rfl | rfl
    · exact ⟨hcr.le.trans hr1.le, le_rfl,
        by rw [abs_of_nonneg (by linarith)]; linarith,
        by rw [abs_of_nonneg (by linarith)]; linarith⟩
    · exact ⟨le_rfl, hcr.le.trans hr1.le,
        by rw [abs_of_neg (by linarith)]; linarith,
        by rw [abs_of_neg (by linarith)]; linarith⟩
  have h_eq : ∀ θ : ℝ,
      ‖Q ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
      ‖A ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ =
      ‖Q ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := fun θ => by
    rw [hA_bdry _ (hnorm_rot r₀ hr₀_pos θ), div_one]
  have h_eq_fn : (fun ε : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖Q ((s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
      ‖A ((s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) =
      fun ε : ℝ => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖Q ((s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
        ‖A ((s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
    ext ε; exact intervalIntegral.integral_of_le (by positivity)
  rw [h_eq_fn, intervalIntegral.integral_of_le (by positivity)]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · filter_upwards [hsev] with ε hε
    have hc_map : Continuous (fun θ : ℝ => (s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
    have hmem : ∀ θ : ℝ, (s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ K := fun θ => by
      show c ≤ ‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ∧
        ‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 ∧
        |‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - ρ| ≥ ε₀ ∧
        |‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - c / ρ| ≥ ε₀
      rw [hnorm_rot (s ε) (hc0.trans_le hε.1) θ]; exact hε
    exact (hQA_cont.comp_continuous hc_map hmem).aestronglyMeasurable
  · filter_upwards [hsev] with ε hε
    refine Eventually.of_forall fun θ => ?_
    have hm : (s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ K := by
      show c ≤ ‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ∧
        ‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 ∧
        |‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - ρ| ≥ ε₀ ∧
        |‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - c / ρ| ≥ ε₀
      rw [hnorm_rot (s ε) (hc0.trans_le hε.1) θ]; exact hε
    simpa only [Real.norm_eq_abs] using hM _ hm
  · refine Eventually.of_forall fun θ => ?_
    rw [← h_eq θ]
    have ht_z : Tendsto (fun ε : ℝ => (s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝 ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      ((Complex.continuous_ofReal.tendsto r₀).comp hs).mul_const _
    have ht_within : Tendsto (fun ε : ℝ => (s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
        (𝓝[>] (0 : ℝ)) (𝓝[K] ((r₀ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_z (by
        filter_upwards [hsev] with ε hε
        show c ≤ ‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ∧
          ‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ ≤ 1 ∧
          |‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - ρ| ≥ ε₀ ∧
          |‖(s ε : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ - c / ρ| ≥ ε₀
        rw [hnorm_rot (s ε) (hc0.trans_le hε.1) θ]; exact hε)
    exact (hQA_cont.continuousWithinAt (hr₀_mem θ)).tendsto.comp ht_within

private lemma schuster_circle_bound {c ρ q r : ℝ} (hc0 : 0 < c) (hρ0 : 0 < ρ)
    (hq0 : 0 < q) (hq1 : q < 1) (hr_lo : c < r) (hr_hi : r < 1) (hr_ne : r ≠ ρ) (hr_p2 : r ≠ c / ρ)
    {w₀ p₂ : ℂ} (hw₀_norm : ‖w₀‖ = ρ) (hp₂_norm : ‖p₂‖ = c / ρ)
    (hw₀_ne : w₀ ≠ 0) (hp₂_ne : p₂ ≠ 0)
    {φ Hφ : ℂ → ℂ} (hφ_bd : ∀ z ∈ annulus c, ‖φ z‖ ≤ 1)
    {Uφ : Set ℂ} (hHφ_diff : DifferentiableOn ℂ Hφ Uφ)
    (hmemU_ann : ∀ z : ℂ, c < ‖z‖ → ‖z‖ < 1 → z ∈ Uφ)
    (hHφ_eq : ∀ z ∈ annulus c, z ≠ (ρ : ℂ) → z ≠ w₀ → z ≠ p₂ →
      Hφ z / (z - w₀) = φ z * (-(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
          (thetaE q (z / w₀) * thetaE q (conj w₀ * z))) /
        (z * (((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / p₂)) /
          (thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z)))))
    (hne_rz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q ((ρ : ℂ) * z) ≠ 0)
    (hne_cpz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q (conj p₂ * z) ≠ 0)
    (hne_cwz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q (conj w₀ * z) ≠ 0)
    (hne_zρ : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ (ρ : ℂ) → thetaE q (z / (ρ : ℂ)) ≠ 0)
    (hne_zw0 : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ w₀ → thetaE q (z / w₀) ≠ 0)
    (hne_zp2 : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ p₂ → thetaE q (z / p₂) ≠ 0) :
    ‖∮ z in C(0, r), Hφ z / (z - w₀)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖-(thetaE q (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / p₂) *
            thetaE q (conj p₂ * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) /
          (thetaE q (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / w₀) *
            thetaE q (conj w₀ * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))‖ /
        ‖((c : ℂ) / ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
          (thetaE q (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / (ρ : ℂ)) *
            thetaE q (((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) / p₂)) /
          (thetaE q ((ρ : ℂ) * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) *
            thetaE q (conj p₂ * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))))‖ := by
  have hr_pos : 0 < r := hc0.trans hr_lo
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  let rot : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hzn : ∀ θ : ℝ, ‖rot θ‖ = r := fun θ => by
    dsimp only [rot]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  let Q : ℂ → ℂ := fun z =>
    -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
      (thetaE q (z / w₀) * thetaE q (conj w₀ * z))
  let A : ℂ → ℂ := fun z =>
    ((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / p₂)) /
      (thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z))
  change ‖∮ z in C(0, r), Hφ z / (z - w₀)‖ ≤
    ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q (rot θ)‖ / ‖A (rot θ)‖
  rw [circleIntegral]
  simp only [zero_add, circleMap, deriv_circleMap]
  calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
            (Hφ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w₀))‖
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
            (Hφ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w₀))‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by positivity)
    _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q (rot θ)‖ / ‖A (rot θ)‖ := by
        have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
              (Hφ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w₀))‖ ≤
            ‖Q (rot θ)‖ / ‖A (rot θ)‖ := by
          intro θ _
          rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]
          change ‖(rot θ * Complex.I) • (Hφ (rot θ) / (rot θ - w₀))‖ ≤ ‖Q (rot θ)‖ / ‖A (rot θ)‖
          have hz_ann : rot θ ∈ annulus c := ⟨by rw [hzn]; exact hr_lo, by rw [hzn]; exact hr_hi⟩
          have hne_ρ : rot θ ≠ (ρ : ℂ) := fun heq => hr_ne (by rw [← hzn θ, heq]; simp [abs_of_pos hρ0])
          have hne_w0 : rot θ ≠ w₀ := fun heq => hr_ne (by rw [← hzn θ, heq, hw₀_norm])
          have hne_p2 : rot θ ≠ p₂ := fun heq => hr_p2 (by rw [← hzn θ, heq, hp₂_norm])
          rw [hHφ_eq (rot θ) hz_ann hne_ρ hne_w0 hne_p2, smul_eq_mul]
          change ‖(rot θ * Complex.I) * (φ (rot θ) * Q (rot θ) / (rot θ * A (rot θ)))‖ ≤
            ‖Q (rot θ)‖ / ‖A (rot θ)‖
          rw [norm_mul (rot θ * Complex.I), norm_mul (rot θ) Complex.I, Complex.norm_I, mul_one,
            norm_div, norm_mul (φ (rot θ)), norm_mul (rot θ) (A (rot θ)), hzn θ]
          have hφ1 : ‖φ (rot θ)‖ ≤ 1 := hφ_bd (rot θ) hz_ann
          have hmul_cancel : r * (‖φ (rot θ)‖ * ‖Q (rot θ)‖ / (r * ‖A (rot θ)‖)) =
              ‖φ (rot θ)‖ * (‖Q (rot θ)‖ / ‖A (rot θ)‖) := by
            calc r * (‖φ (rot θ)‖ * ‖Q (rot θ)‖ / (r * ‖A (rot θ)‖))
                = (r * (‖φ (rot θ)‖ * ‖Q (rot θ)‖)) / (r * ‖A (rot θ)‖) := (mul_div_assoc _ _ _).symm
              _ = (‖φ (rot θ)‖ * ‖Q (rot θ)‖) / ‖A (rot θ)‖ := mul_div_mul_left _ _ hr_pos.ne'
              _ = ‖φ (rot θ)‖ * (‖Q (rot θ)‖ / ‖A (rot θ)‖) := mul_div_assoc _ _ _
          calc r * (‖φ (rot θ)‖ * ‖Q (rot θ)‖ / (r * ‖A (rot θ)‖))
              = ‖φ (rot θ)‖ * (‖Q (rot θ)‖ / ‖A (rot θ)‖) := hmul_cancel
            _ ≤ 1 * (‖Q (rot θ)‖ / ‖A (rot θ)‖) :=
                mul_le_mul_of_nonneg_right hφ1 (div_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖Q (rot θ)‖ / ‖A (rot θ)‖ := one_mul _
        have hcont_L : Continuous (fun θ : ℝ =>
            ‖((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) •
              (Hφ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - w₀))‖) := by
          refine Continuous.norm ?_
          have hc_z : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by fun_prop
          refine (hc_z.mul continuous_const).mul ?_
          refine Continuous.div ?_ (hc_z.sub continuous_const) fun θ =>
            sub_ne_zero.mpr fun heq => hr_ne (by
              have := congrArg norm heq
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                Complex.norm_exp_ofReal_mul_I, mul_one, hw₀_norm] at this; exact this)
          refine hHφ_diff.continuousOn.comp_continuous hc_z fun θ => hmemU_ann _ ?_ ?_
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_lo
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_hi
        have hcont_R : Continuous (fun θ : ℝ => ‖Q (rot θ)‖ / ‖A (rot θ)‖) := by
          have hsimp : (fun θ : ℝ => ‖Q (rot θ)‖ / ‖A (rot θ)‖) = fun θ : ℝ =>
              (r * ‖thetaE q ((ρ : ℂ) * rot θ)‖ * ‖thetaE q (conj p₂ * rot θ)‖ ^ 2) /
              (c * ‖thetaE q (rot θ / (ρ : ℂ))‖ * ‖thetaE q (rot θ / w₀)‖ * ‖thetaE q (conj w₀ * rot θ)‖) := by
            ext θ
            exact schuster_qa_norm_eq hc0 hr_pos (hzn θ)
              (hne_zρ _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le)
                fun heq => hr_ne (by rw [← hzn θ, heq]; simp [abs_of_pos hρ0]))
              (hne_zw0 _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le)
                fun heq => hr_ne (by rw [← hzn θ, heq, hw₀_norm]))
              (hne_cwz _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le))
              (hne_rz _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le))
              (hne_cpz _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le))
              (hne_zp2 _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le)
                fun heq => hr_p2 (by rw [← hzn θ, heq, hp₂_norm]))
          rw [hsimp]
          have hc_z : Continuous rot := by dsimp only [rot]; fun_prop
          have hce : ∀ (g : ℂ → ℂ), Continuous g → (∀ θ : ℝ, g (rot θ) ≠ 0) →
              Continuous (fun θ : ℝ => ‖thetaE q (g (rot θ))‖) := fun g hg hne =>
            Continuous.norm (continuous_iff_continuousAt.mpr fun θ =>
              ContinuousAt.comp (g := thetaE q) (f := fun t : ℝ => g (rot t))
                (thetaE_differentiableAt hq0.le hq1 (hne θ)).continuousAt (hg.comp hc_z).continuousAt)
          have hne_z : ∀ θ : ℝ, rot θ ≠ 0 := fun θ =>
            norm_pos_iff.mp (by rw [hzn θ]; exact hr_pos)
          refine ((continuous_const.mul (hce (fun z => (ρ : ℂ) * z) (continuous_const.mul continuous_id)
            (fun θ => mul_ne_zero hρC (hne_z θ)))).mul
            ((hce (fun z => conj p₂ * z) (continuous_const.mul continuous_id)
              (fun θ => mul_ne_zero ((map_ne_zero _).mpr hp₂_ne) (hne_z θ))).pow 2)).div
            (((continuous_const.mul (hce (fun z => z / (ρ : ℂ)) (continuous_id.div_const _)
              (fun θ => div_ne_zero (hne_z θ) hρC))).mul
              (hce (fun z => z / w₀) (continuous_id.div_const _)
                (fun θ => div_ne_zero (hne_z θ) hw₀_ne))).mul
              (hce (fun z => conj w₀ * z) (continuous_const.mul continuous_id)
                (fun θ => mul_ne_zero ((map_ne_zero _).mpr hw₀_ne) (hne_z θ)))) fun θ =>
            mul_ne_zero (mul_ne_zero (mul_ne_zero hc0.ne'
              (norm_ne_zero_iff.mpr (hne_zρ _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le)
                fun heq => hr_ne (by rw [← hzn θ, heq]; simp [abs_of_pos hρ0]))))
              (norm_ne_zero_iff.mpr (hne_zw0 _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le)
                fun heq => hr_ne (by rw [← hzn θ, heq, hw₀_norm]))))
              (norm_ne_zero_iff.mpr (hne_cwz _ (by rw [hzn]; exact hr_lo.le) (by rw [hzn]; exact hr_hi.le)))
        exact intervalIntegral.integral_mono_on (by positivity)
          (hcont_L.intervalIntegrable 0 (2 * Real.pi))
          (hcont_R.intervalIntegrable 0 (2 * Real.pi)) hpt

private lemma schuster_thetaE_div_ne_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z a : ℂ}
    (hz : z ≠ 0) (ha : a ≠ 0) (hne : z ≠ a)
    (hlo : q < ‖z / a‖) (hhi : ‖z / a‖ < q⁻¹) : thetaE q (z / a) ≠ 0 := by
  intro hz0
  obtain ⟨k, hk⟩ := (thetaE_eq_zero_iff hq0 hq1 (div_ne_zero hz ha)).mp hz0
  have hn : ‖z / a‖ = q ^ k := by
    rw [hk, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
  have hk0 : k = 0 := by
    by_contra hne0
    rcases lt_or_gt_of_ne hne0 with hlt | hgt
    · have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show k ≤ -1 by omega)
      rw [zpow_neg_one] at this; linarith
    · have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show 1 ≤ k by omega)
      rw [zpow_one] at this; linarith
  subst hk0; rw [zpow_zero] at hk
  exact hne ((div_eq_one_iff_eq ha).mp hk)

private lemma schuster_qa_continuousOn {c ρ q ε₀ : ℝ} (hc0 : 0 < c) (hρ0 : 0 < ρ)
    (hq0 : 0 < q) (hq1 : q < 1) (hε₀_pos : 0 < ε₀)
    {w₀ p₂ : ℂ} (hw₀_norm : ‖w₀‖ = ρ) (hp₂_norm : ‖p₂‖ = c / ρ)
    (hw₀_ne : w₀ ≠ 0) (hp₂_ne : p₂ ≠ 0)
    (hne_rz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q ((ρ : ℂ) * z) ≠ 0)
    (hne_cpz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q (conj p₂ * z) ≠ 0)
    (hne_cwz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q (conj w₀ * z) ≠ 0)
    (hne_zρ : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ (ρ : ℂ) → thetaE q (z / (ρ : ℂ)) ≠ 0)
    (hne_zw0 : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ w₀ → thetaE q (z / w₀) ≠ 0)
    (hne_zp2 : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ p₂ → thetaE q (z / p₂) ≠ 0) :
    ContinuousOn (fun z : ℂ =>
      ‖-(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
          (thetaE q (z / w₀) * thetaE q (conj w₀ * z))‖ /
        ‖((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / p₂)) /
          (thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z))‖)
      {z : ℂ | c ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ |‖z‖ - ρ| ≥ ε₀ ∧ |‖z‖ - c / ρ| ≥ ε₀} := by
  set K : Set ℂ := {z : ℂ | c ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ |‖z‖ - ρ| ≥ ε₀ ∧ |‖z‖ - c / ρ| ≥ ε₀}
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hc_z_ne : ∀ z ∈ K, z ≠ 0 := fun z hz => norm_pos_iff.mp (hc0.trans_le hz.1)
  have hce : ∀ (g : ℂ → ℂ), Continuous g → (∀ z ∈ K, g z ≠ 0) → ContinuousOn (fun z => thetaE q (g z)) K :=
    fun g hg hne z hz =>
      ((thetaE_differentiableAt hq0.le hq1 (hne z hz)).continuousAt.comp hg.continuousAt).continuousWithinAt
  have hQ_c : ContinuousOn (fun z => -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
      (thetaE q (z / w₀) * thetaE q (conj w₀ * z))) K :=
    (((hce (fun z => z / p₂) (continuous_id.div_const _) fun z hz => div_ne_zero (hc_z_ne z hz) hp₂_ne).mul
      (hce (fun z => conj p₂ * z) (continuous_const.mul continuous_id) fun z hz => mul_ne_zero ((map_ne_zero _).mpr hp₂_ne) (hc_z_ne z hz))).neg).div
    ((hce (fun z => z / w₀) (continuous_id.div_const _) fun z hz => div_ne_zero (hc_z_ne z hz) hw₀_ne).mul
      (hce (fun z => conj w₀ * z) (continuous_const.mul continuous_id) fun z hz => mul_ne_zero ((map_ne_zero _).mpr hw₀_ne) (hc_z_ne z hz)))
    fun z hz => mul_ne_zero
      (hne_zw0 z hz.1 hz.2.1 fun heq => by have := hz.2.2.1; rw [heq, hw₀_norm, sub_self, abs_zero] at this; linarith)
      (hne_cwz z hz.1 hz.2.1)
  have hA_c : ContinuousOn (fun z => ((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / p₂)) /
      (thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z))) K :=
    ((continuousOn_const.div continuousOn_id (fun z hz => hc_z_ne z hz)).mul
      ((hce (fun z => z / (ρ : ℂ)) (continuous_id.div_const _) fun z hz => div_ne_zero (hc_z_ne z hz) hρC).mul
       (hce (fun z => z / p₂) (continuous_id.div_const _) fun z hz => div_ne_zero (hc_z_ne z hz) hp₂_ne))).div
    ((hce (fun z => (ρ : ℂ) * z) (continuous_const.mul continuous_id) fun z hz => mul_ne_zero hρC (hc_z_ne z hz)).mul
      (hce (fun z => conj p₂ * z) (continuous_const.mul continuous_id) fun z hz => mul_ne_zero ((map_ne_zero _).mpr hp₂_ne) (hc_z_ne z hz)))
    fun z hz => mul_ne_zero (hne_rz z hz.1 hz.2.1) (hne_cpz z hz.1 hz.2.1)
  have hA_ne : ∀ z ∈ K, ‖((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / p₂)) /
      (thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z))‖ ≠ 0 := fun z hz => norm_ne_zero_iff.mpr <|
    div_ne_zero (mul_ne_zero (div_ne_zero hcC (hc_z_ne z hz))
      (mul_ne_zero
        (hne_zρ z hz.1 hz.2.1 fun heq => by have := hz.2.2.1; rw [heq] at this; simp [abs_of_pos hρ0] at this; linarith)
        (hne_zp2 z hz.1 hz.2.1 fun heq => by have := hz.2.2.2; rw [heq, hp₂_norm, sub_self, abs_zero] at this; linarith)))
      (mul_ne_zero (hne_rz z hz.1 hz.2.1) (hne_cpz z hz.1 hz.2.1))
  exact hQ_c.norm.div hA_c.norm hA_ne

private lemma schuster_conj_e_unit {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {z a : ℂ}
    (hz : ‖z‖ = 1) (ha : a ≠ 0) :
    thetaE q (conj a * z) = -(conj a * z) * conj (thetaE q (z / a)) := by
  have hz_inv : z⁻¹ = conj z := by
    have hmul : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hconj_arg : conj (a / z) = conj a * z := by
    rw [map_div₀, ← hz_inv, div_inv_eq_mul]
  calc thetaE q (conj a * z)
      = thetaE q (conj (a / z)) := by rw [hconj_arg]
    _ = conj (thetaE q (a / z)) := thetaE_conj hq0.le hq1 (a / z)
    _ = conj (thetaE q ((z / a)⁻¹)) := by rw [inv_div]
    _ = conj (-thetaE q (z / a) / (z / a)) := by
        rw [thetaE_inv (div_ne_zero (norm_pos_iff.mp (by rw [hz]; norm_num)) ha)]
    _ = conj (-(a / z) * thetaE q (z / a)) := by congr 1; field_simp [ha]
    _ = -(conj a * z) * conj (thetaE q (z / a)) := by
        rw [map_mul, map_neg, hconj_arg]

private lemma schuster_conj_e_c {c q : ℝ} (hc0 : 0 < c) (hq_eq : q = c ^ 2) (hq0 : 0 < q) (hq1 : q < 1)
    {z a : ℂ} (hz : ‖z‖ = c) (ha : a ≠ 0) :
    thetaE q (z / a) = conj (thetaE q (conj a * z)) := by
  have hmul : z * conj z = (q : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, hq_eq]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz ▸ hc0)
  have harg : z / a = (q : ℂ) / (a * conj z) := by
    field_simp [ha, (map_ne_zero (starRingEnd ℂ)).mpr hz_ne]
    exact hmul
  rw [harg, thetaE_q_div hq0 hq1 (mul_ne_zero ha ((map_ne_zero _).mpr hz_ne)),
    ← thetaE_conj hq0.le hq1]
  simp [map_mul]

private lemma schuster_A_unit {c ρ q : ℝ} (hc0 : 0 < c) (hρ0 : 0 < ρ)
    (hq0 : 0 < q) (hq1 : q < 1) {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (hcr : c < ρ) (hr1 : ρ < 1)
    (hne_zρ : ∀ w : ℂ, c ≤ ‖w‖ → ‖w‖ ≤ 1 → w ≠ (ρ : ℂ) → thetaE q (w / (ρ : ℂ)) ≠ 0)
    (hne_zp2 : ∀ w : ℂ, c ≤ ‖w‖ → ‖w‖ ≤ 1 → w ≠ (-((c / ρ : ℝ) : ℂ)) * u →
      thetaE q (w / ((-((c / ρ : ℝ) : ℂ)) * u)) ≠ 0) :
    ‖((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / ((-((c / ρ : ℝ) : ℂ)) * u))) /
      (thetaE q ((ρ : ℂ) * z) * thetaE q (conj ((-((c / ρ : ℝ) : ℂ)) * u) * z))‖ = 1 := by
  set p₂ : ℂ := (-((c / ρ : ℝ) : ℂ)) * u
  have hp₂_norm : ‖p₂‖ = c / ρ := by
    dsimp only [p₂]; rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
  have hp₂_ne : p₂ ≠ 0 := norm_pos_iff.mp (hp₂_norm ▸ by positivity)
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hcρ_hi : c / ρ < 1 := (div_lt_one hρ0).mpr hcr
  have h1 := schuster_conj_e_unit hq0 hq1 hz hρC
  have h2 := schuster_conj_e_unit hq0 hq1 hz hp₂_ne
  rw [Complex.conj_ofReal] at h1
  rw [h1, h2]
  have hn1 : ‖-((ρ : ℂ) * z)‖ = ρ := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hz, mul_one]
  have hn2 : ‖-(conj p₂ * z)‖ = c / ρ := by
    rw [norm_neg, norm_mul, RCLike.norm_conj, hp₂_norm, hz, mul_one]
  have hne1 : ‖thetaE q (z / (ρ : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_zρ z (by linarith) hz.le (by
    intro heq; subst heq; simp [abs_of_pos hρ0] at hz; linarith))
  have hne2 : ‖thetaE q (z / p₂)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_zp2 z (by linarith) hz.le (by
    intro heq; subst heq; linarith))
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, hz, div_one,
    RCLike.norm_conj, hn1, hn2]
  field_simp [hρ0.ne', hc0.ne', hne1, hne2]

private lemma schuster_A_c {c ρ q : ℝ} (hc0 : 0 < c) (hρ0 : 0 < ρ)
    (hq_eq : q = c ^ 2) (hq0 : 0 < q) (hq1 : q < 1) {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = c)
    (hcr : c < ρ) (hr1 : ρ < 1)
    (hne_rz : ∀ w : ℂ, c ≤ ‖w‖ → ‖w‖ ≤ 1 → thetaE q ((ρ : ℂ) * w) ≠ 0)
    (hne_cpz : ∀ w : ℂ, c ≤ ‖w‖ → ‖w‖ ≤ 1 → thetaE q (conj ((-((c / ρ : ℝ) : ℂ)) * u) * w) ≠ 0) :
    ‖((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / ((-((c / ρ : ℝ) : ℂ)) * u))) /
      (thetaE q ((ρ : ℂ) * z) * thetaE q (conj ((-((c / ρ : ℝ) : ℂ)) * u) * z))‖ = 1 := by
  set p₂ : ℂ := (-((c / ρ : ℝ) : ℂ)) * u
  have hp₂_norm : ‖p₂‖ = c / ρ := by
    dsimp only [p₂]; rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
  have hp₂_ne : p₂ ≠ 0 := norm_pos_iff.mp (hp₂_norm ▸ by positivity)
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have h1 := schuster_conj_e_c hc0 hq_eq hq0 hq1 hz hρC
  have h2 := schuster_conj_e_c hc0 hq_eq hq0 hq1 hz hp₂_ne
  rw [Complex.conj_ofReal] at h1
  rw [h1, h2]
  have hne1 : ‖thetaE q ((ρ : ℂ) * z)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_rz z hz.ge (by linarith))
  have hne2 : ‖thetaE q (conj p₂ * z)‖ ≠ 0 := norm_ne_zero_iff.mpr (hne_cpz z hz.ge (by linarith))
  simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, hz,
    div_self hc0.ne', one_mul, RCLike.norm_conj]
  rw [mul_comm (conj p₂) z] at hne2 ⊢
  field_simp [hne1, hne2]

private lemma schuster_Q_unit_re {c ρ q : ℝ} (hc0 : 0 < c) (hρ0 : 0 < ρ)
    (hq0 : 0 < q) (hq1 : q < 1) {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1)
    (hcr : c < ρ) (hr1 : ρ < 1)
    (hne_zw0 : ∀ w : ℂ, c ≤ ‖w‖ → ‖w‖ ≤ 1 → w ≠ (ρ : ℂ) * u →
      thetaE q (w / ((ρ : ℂ) * u)) ≠ 0) :
    let w₀ : ℂ := (ρ : ℂ) * u
    let p₂ : ℂ := (-((c / ρ : ℝ) : ℂ)) * u
    let Qz : ℂ := -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
      (thetaE q (z / w₀) * thetaE q (conj w₀ * z))
    Qz = ((Norm.norm Qz : ℝ) : ℂ) := by
  intro w₀ p₂ Qz
  have hw₀_norm : ‖w₀‖ = ρ := by
    dsimp only [w₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hu, mul_one]
  have hp₂_norm : ‖p₂‖ = c / ρ := by
    dsimp only [p₂]; rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (hw₀_norm ▸ hρ0)
  have hp₂_ne : p₂ ≠ 0 := norm_pos_iff.mp (hp₂_norm ▸ by positivity)
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have h1 := schuster_conj_e_unit hq0 hq1 hz hp₂_ne
  have h2 := schuster_conj_e_unit hq0 hq1 hz hw₀_ne
  have hratio : conj p₂ / conj w₀ = -((c / ρ ^ 2 : ℝ) : ℂ) := by
    dsimp only [p₂, w₀]
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    have hcu : conj u ≠ 0 := (map_ne_zero _).mpr hu_ne
    push_cast; field_simp [hcu, hρC]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  have hne_ew : thetaE q (z / w₀) ≠ 0 := hne_zw0 z (by linarith) hz.le (by
    intro heq; subst heq; linarith)
  have hQ_eq : -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
        (thetaE q (z / w₀) * thetaE q (conj w₀ * z)) = ((c / ρ ^ 2 : ℝ) : ℂ) *
      ((‖thetaE q (z / p₂)‖ ^ 2 / ‖thetaE q (z / w₀)‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, h2]
    have hp_mul : thetaE q (z / p₂) * conj (thetaE q (z / p₂)) = ((‖thetaE q (z / p₂)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hw_mul : thetaE q (z / w₀) * conj (thetaE q (z / w₀)) = ((‖thetaE q (z / w₀)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc -(thetaE q (z / p₂) * (-(conj p₂ * z) * conj (thetaE q (z / p₂)))) /
            (thetaE q (z / w₀) * (-(conj w₀ * z) * conj (thetaE q (z / w₀))))
        = -(conj p₂ / conj w₀) *
            ((thetaE q (z / p₂) * conj (thetaE q (z / p₂))) /
             (thetaE q (z / w₀) * conj (thetaE q (z / w₀)))) := by
          have hcw : conj w₀ ≠ 0 := (map_ne_zero _).mpr hw₀_ne
          field_simp [hcw, hz_ne, hne_ew, (map_ne_zero _).mpr hne_ew]
      _ = ((c / ρ ^ 2 : ℝ) : ℂ) *
            ((‖thetaE q (z / p₂)‖ ^ 2 / ‖thetaE q (z / w₀)‖ ^ 2 : ℝ) : ℂ) := by
          rw [hratio, hp_mul, hw_mul]; push_cast; ring
  change Qz = ((‖Qz‖ : ℝ) : ℂ)
  dsimp only [Qz]
  rw [hQ_eq, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma schuster_Q_c_re {c ρ q : ℝ} (hc0 : 0 < c) (hρ0 : 0 < ρ)
    (hq_eq : q = c ^ 2) (hq0 : 0 < q) (hq1 : q < 1) {u z : ℂ} (hu : ‖u‖ = 1) (hz : ‖z‖ = c) :
    let w₀ : ℂ := (ρ : ℂ) * u
    let p₂ : ℂ := (-((c / ρ : ℝ) : ℂ)) * u
    let Qz : ℂ := -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
      (thetaE q (z / w₀) * thetaE q (conj w₀ * z))
    Qz = -((Norm.norm Qz : ℝ) : ℂ) := by
  intro w₀ p₂ Qz
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (by
    dsimp only [w₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hu, mul_one]; exact hρ0)
  have hp₂_ne : p₂ ≠ 0 := norm_pos_iff.mp (by
    dsimp only [p₂]; rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hu, mul_one]; positivity)
  have h1 := schuster_conj_e_c hc0 hq_eq hq0 hq1 hz hp₂_ne
  have h2 := schuster_conj_e_c hc0 hq_eq hq0 hq1 hz hw₀_ne
  have hQ_eq : -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
        (thetaE q (z / w₀) * thetaE q (conj w₀ * z)) =
      -((‖thetaE q (conj p₂ * z)‖ ^ 2 / ‖thetaE q (conj w₀ * z)‖ ^ 2 : ℝ) : ℂ) := by
    rw [h1, h2, mul_comm (conj (thetaE q (conj p₂ * z))), mul_comm (conj (thetaE q (conj w₀ * z))),
      Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast; ring
  change Qz = -((‖Qz‖ : ℝ) : ℂ)
  dsimp only [Qz]
  rw [hQ_eq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma schuster_Hφ_w0_norm {c ρ q R₀ : ℝ} (hc0 : 0 < c) (hcr : c < ρ) (hr1 : ρ < 1)
    (hq_eq : q = c ^ 2) {φ : ℂ → ℂ} (hφ_zero : φ (ρ : ℂ) = 0)
    {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1)
    (hE1_pos : 0 < (thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))).re)
    (hE1_eq : thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ)) = ((thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))).re : ℂ))
    (hE2_pos : 0 < (thetaE q (-(c : ℂ))).re)
    (hE2_eq : thetaE q (-(c : ℂ)) = ((thetaE q (-(c : ℂ))).re : ℂ))
    (hEt_pos : 0 < (thetaE q ((ρ ^ 2 : ℝ) : ℂ)).re)
    (hEt_eq : thetaE q ((ρ ^ 2 : ℝ) : ℂ) = ((thetaE q ((ρ ^ 2 : ℝ) : ℂ)).re : ℂ))
    (hP1_pos' : 0 < (thetaP q 1).re)
    (hP1_eq' : thetaP q 1 = ((thetaP q 1).re : ℂ))
    (hR₀_eq : R₀ = (thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))).re * (thetaE q (-(c : ℂ))).re /
      ((thetaP q 1).re ^ 2 * (thetaE q ((ρ ^ 2 : ℝ) : ℂ)).re))
    (hR₀_pos : 0 < R₀) :
    let w₀ : ℂ := (ρ : ℂ) * u
    let p₂ : ℂ := (-((c / ρ : ℝ) : ℂ)) * u
    ‖dslope φ (ρ : ℂ) w₀ * (-(thetaE q ((ρ : ℂ) * w₀) * thetaE q (conj p₂ * w₀) ^ 2)) /
      ((c : ℂ) * dslope (fun t : ℂ => thetaE q (t / (ρ : ℂ))) (ρ : ℂ) w₀ *
        dslope (fun t : ℂ => thetaE q (t / w₀)) w₀ w₀ * thetaE q (conj w₀ * w₀))‖ =
    ‖φ w₀‖ * R₀ /
      ‖((c : ℂ) / w₀) * (thetaE q (w₀ / (ρ : ℂ)) * thetaE q (w₀ / p₂)) /
        (thetaE q ((ρ : ℂ) * w₀) * thetaE q (conj p₂ * w₀))‖ := by
  intro w₀ p₂
  have hρ0 : 0 < ρ := hc0.trans hcr
  have hq0 : 0 < q := by rw [hq_eq]; positivity
  have hq1 : q < 1 := by rw [hq_eq]; nlinarith
  have hqt_lo : q < ρ ^ 2 := by rw [hq_eq]; nlinarith
  have hqt_hi : ρ ^ 2 < 1 := by nlinarith
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hw₀_ne : w₀ ≠ 0 := mul_ne_zero hρC hu_ne
  have hρ_ne_w0 : w₀ ≠ (ρ : ℂ) := by
    intro heq; dsimp only [w₀] at heq
    exact hu1 (mul_left_cancel₀ hρC (heq.trans (mul_one (ρ : ℂ)).symm))
  have hcu_mul : conj u * u = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have hw₀_p2 : w₀ / p₂ = -((ρ ^ 2 / c : ℝ) : ℂ) := by
    dsimp only [w₀, p₂]; push_cast; field_simp [hcC, hρC, hu_ne]
  have hcp2_w0 : conj p₂ * w₀ = -(c : ℂ) := by
    dsimp only [p₂, w₀]; simp only [map_mul, map_neg, Complex.conj_ofReal]
    calc -((c / ρ : ℝ) : ℂ) * conj u * ((ρ : ℂ) * u)
        = -(((c / ρ : ℝ) : ℂ) * (ρ : ℂ)) * (conj u * u) := by ring
      _ = -(c : ℂ) := by rw [hcu_mul, mul_one]; push_cast; field_simp [hρC]
  have hcw0_w0 : conj w₀ * w₀ = ((ρ ^ 2 : ℝ) : ℂ) := by
    dsimp only [w₀]; simp only [map_mul, Complex.conj_ofReal]
    calc (ρ : ℂ) * conj u * ((ρ : ℂ) * u) = ((ρ : ℂ) ^ 2) * (conj u * u) := by ring
      _ = ((ρ ^ 2 : ℝ) : ℂ) := by rw [hcu_mul, mul_one]; push_cast; rfl
  have hd_zw0 : HasDerivAt (fun z : ℂ => thetaE q (z / w₀)) (-(thetaP q 1) ^ 2 / w₀) w₀ := by
    have hte : HasDerivAt (thetaE q) (-(thetaP q 1) ^ 2) (w₀ / w₀) := by
      rw [div_self hw₀_ne]; exact thetaE_deriv_one hq0.le hq1
    have h1 : HasDerivAt (thetaE q ∘ fun z : ℂ => z / w₀) (-(thetaP q 1) ^ 2 * (1 / w₀)) w₀ :=
      HasDerivAt.comp w₀ hte ((hasDerivAt_id w₀).div_const w₀)
    have h2 : -(thetaP q 1) ^ 2 * (1 / w₀) = -(thetaP q 1) ^ 2 / w₀ := by ring
    rwa [h2] at h1
  have hds_at_w0 : dslope (fun z : ℂ => thetaE q (z / w₀)) w₀ w₀ = -(thetaP q 1) ^ 2 / w₀ := by
    rw [dslope_same, hd_zw0.deriv]
  have hA_w0_eq : ((c : ℂ) / w₀) * (thetaE q (w₀ / (ρ : ℂ)) * thetaE q (w₀ / p₂)) /
        (thetaE q ((ρ : ℂ) * w₀) * thetaE q (conj p₂ * w₀)) =
      ((c / ρ : ℝ) : ℂ) / u * (thetaE q u * thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))) /
        (thetaE q ((ρ ^ 2 : ℝ) * u) * thetaE q (-(c : ℂ))) := by
    rw [show w₀ / (ρ : ℂ) = u by dsimp only [w₀]; field_simp [hρC],
      hw₀_p2, hcp2_w0, show (ρ : ℂ) * w₀ = ((ρ ^ 2 : ℝ) : ℂ) * u by dsimp only [w₀]; push_cast; ring]
    dsimp only [w₀]; push_cast; field_simp [hρC, hu_ne]
  have hEu_ne : thetaE q u ≠ 0 := by
    intro hz; obtain ⟨k, hk⟩ := (thetaE_eq_zero_iff hq0 hq1 hu_ne).mp hz
    have hn : (1 : ℝ) = q ^ k := by rw [← hu, hk, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
    have hk0 : k = 0 := by
      by_contra hne0; rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show k ≤ -1 by omega)
        rw [zpow_neg_one] at this; linarith [(one_lt_inv₀ hq0).mpr hq1]
      · have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show 1 ≤ k by omega)
        rw [zpow_one] at this; linarith
    subst hk0; rw [zpow_zero] at hk; exact hu1 hk
  have hEru_ne : thetaE q (((ρ ^ 2 : ℝ) : ℂ) * u) ≠ 0 :=
    thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, mul_one]; exact hqt_lo)
      (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, mul_one]; exact hqt_hi)
  have hEq_div : dslope φ (ρ : ℂ) w₀ * (-(thetaE q ((ρ : ℂ) * w₀) * thetaE q (conj p₂ * w₀) ^ 2)) /
        ((c : ℂ) * dslope (fun t : ℂ => thetaE q (t / (ρ : ℂ))) (ρ : ℂ) w₀ *
          dslope (fun t : ℂ => thetaE q (t / w₀)) w₀ w₀ * thetaE q (conj w₀ * w₀)) =
      φ w₀ * (R₀ : ℂ) /
        (((c : ℂ) / w₀) * (thetaE q (w₀ / (ρ : ℂ)) * thetaE q (w₀ / p₂)) /
          (thetaE q ((ρ : ℂ) * w₀) * thetaE q (conj p₂ * w₀))) := by
    rw [dslope_of_ne φ hρ_ne_w0, slope_def_field, hφ_zero, sub_zero,
      dslope_of_ne (fun t : ℂ => thetaE q (t / (ρ : ℂ))) hρ_ne_w0, slope_def_field,
      show thetaE q ((ρ : ℂ) / (ρ : ℂ)) = 0 by rw [div_self hρC, thetaE_one], sub_zero,
      hds_at_w0, hcw0_w0, hA_w0_eq, hcp2_w0,
      show w₀ / (ρ : ℂ) = u by dsimp only [w₀]; field_simp [hρC],
      show (ρ : ℂ) * w₀ = ((ρ ^ 2 : ℝ) : ℂ) * u by dsimp only [w₀]; push_cast; ring,
      hE1_eq, hE2_eq, hEt_eq, hP1_eq', hR₀_eq]
    have hs_ne : w₀ - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hρ_ne_w0
    have hE1_ne' : ((thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE1_pos.ne'
    have hE2_ne' : ((thetaE q (-(c : ℂ))).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE2_pos.ne'
    have hEt_ne' : ((thetaE q ((ρ ^ 2 : ℝ) : ℂ)).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hEt_pos.ne'
    have hP1_ne' : ((thetaP q 1).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP1_pos'.ne'
    push_cast
    field_simp [hcC, hρC, hu_ne, hw₀_ne, hs_ne, hEu_ne, hEru_ne, hE1_ne', hE2_ne', hEt_ne', hP1_ne']
    have hE1_arg : (-((ρ : ℂ) ^ 2 / (c : ℂ))) = (-((ρ ^ 2 / c : ℝ) : ℂ)) := by push_cast; rfl
    have hE1_ne'' : ((thetaE q (-((ρ : ℂ) ^ 2 / (c : ℂ)))).re : ℂ) ≠ 0 := by rwa [hE1_arg]
    rw [show φ ((ρ : ℂ) * u) * ((ρ : ℂ) * u) * thetaE q ((ρ : ℂ) ^ 2 * u) =
          φ ((ρ : ℂ) * u) * (ρ : ℂ) * u * thetaE q ((ρ : ℂ) ^ 2 * u) by ring,
      ← mul_div_mul_right _ _ hE1_ne'']
  rw [hEq_div, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀_pos.le]

/-- Self-contained elementary proof of Schuster's upper bound on the annulus Möbius
pseudodistance (Wikström 2026, Section 4.1, eq. (16)):
for `0 < c < ρ < 1`, `q = c²`, `φ ∈ Hol(annulus c, closedUnitDisk)` with `φ ρ = 0`,
and `‖u‖ = 1`, `u ≠ 1`,
`‖φ(ρ u)‖ ≤ (c / ρ) * (‖E(-ρ²/c)‖ / ‖E(-c)‖) * (‖E(u)‖ / ‖E(ρ² u)‖)`. -/
theorem schuster_upper_bound {c ρ : ℝ} (hc0 : 0 < c) (hcr : c < ρ) (hr1 : ρ < 1)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (annulus c))
    (hφ_bd : ∀ z ∈ annulus c, ‖φ z‖ ≤ 1)
    (hφ_zero : φ (ρ : ℂ) = 0)
    {u : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    ‖φ ((ρ : ℂ) * u)‖ ≤
      (c / ρ) * (‖thetaE (c ^ 2) (-((ρ ^ 2 / c : ℝ) : ℂ))‖ / ‖thetaE (c ^ 2) (-(c : ℂ))‖) *
        (‖thetaE (c ^ 2) u‖ / ‖thetaE (c ^ 2) ((ρ ^ 2 : ℝ) * u)‖) := by
  set q : ℝ := c ^ 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have hρ0 : 0 < ρ := hc0.trans hcr
  have hqt_lo : q < ρ ^ 2 := by dsimp only [q]; nlinarith
  have hqt_hi : ρ ^ 2 < 1 := by nlinarith
  have hcρ_lo : q < c / ρ := by
    dsimp only [q]; rw [lt_div_iff₀ hρ0]; nlinarith
  have hcρ_hi : c / ρ < 1 := (div_lt_one hρ0).mpr hcr
  set w₀ : ℂ := (ρ : ℂ) * u
  set p₂ : ℂ := (-((c / ρ : ℝ) : ℂ)) * u
  have hw₀_norm : ‖w₀‖ = ρ := by
    dsimp only [w₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hu, mul_one]
  have hp₂_norm : ‖p₂‖ = c / ρ := by
    dsimp only [p₂]; rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hu, mul_one]
  have hw₀_ne : w₀ ≠ 0 := norm_pos_iff.mp (hw₀_norm ▸ hρ0)
  have hp₂_ne : p₂ ≠ 0 := norm_pos_iff.mp (hp₂_norm ▸ by positivity)
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  -- Define A(z), Q(z), and H(z) = Q(z) * (z - w₀) / (z * A(z))
  set A : ℂ → ℂ := fun z =>
    ((c : ℂ) / z) * (thetaE q (z / (ρ : ℂ)) * thetaE q (z / p₂)) /
      (thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z))
  set Q : ℂ → ℂ := fun z =>
    -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
      (thetaE q (z / w₀) * thetaE q (conj w₀ * z))
  -- Product simplification: Q(z) / A(z) cancels the thetaE(z/p₂) and thetaE(conj p₂ * z) factors.
  -- Q(z) / (z * A(z)) = - (thetaE(ρ*z) * thetaE(conj p₂ * z)^2) / (c * thetaE(z/ρ) * thetaE(z/w₀) * thetaE(conj w₀ * z))!
  set N_H : ℂ → ℂ := fun z =>
    -(thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z) ^ 2)
  set D_H : ℂ → ℂ := fun z =>
    (c : ℂ) * thetaE q (z / (ρ : ℂ)) * thetaE q (conj w₀ * z)
  set K_H : ℂ → ℂ := fun z => dslope (fun z => thetaE q (z / w₀)) w₀ z
  -- Check non-vanishing on closed annulus c ≤ ‖z‖ ≤ 1
  have hne_rz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q ((ρ : ℂ) * z) ≠ 0 := by
    intro z hlo hhi
    refine thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1 ?_ ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; dsimp only [q]; nlinarith
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; nlinarith
  have hne_cpz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q (conj p₂ * z) ≠ 0 := by
    intro z hlo hhi
    refine thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1 ?_ ?_
    · rw [norm_mul, RCLike.norm_conj, hp₂_norm]; dsimp only [q]
      calc c ^ 2 = (c / ρ) * (c * ρ) := by field_simp [hρ0.ne']
        _ < (c / ρ) * c := by
          have : c * ρ < c := by nlinarith
          exact mul_lt_mul_of_pos_left this (by positivity)
        _ ≤ (c / ρ) * ‖z‖ := by gcongr
    · rw [norm_mul, RCLike.norm_conj, hp₂_norm]
      calc (c / ρ) * ‖z‖ ≤ (c / ρ) * 1 := by gcongr
        _ < 1 := by linarith
  have hne_cwz : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → thetaE q (conj w₀ * z) ≠ 0 := by
    intro z hlo hhi
    refine thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1 ?_ ?_
    · rw [norm_mul, RCLike.norm_conj, hw₀_norm]; dsimp only [q]; nlinarith
    · rw [norm_mul, RCLike.norm_conj, hw₀_norm]; nlinarith
  have hne_zρ : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ (ρ : ℂ) → thetaE q (z / (ρ : ℂ)) ≠ 0 := fun z hlo hhi hne =>
    schuster_thetaE_div_ne_zero hq0 hq1 (norm_pos_iff.mp (hc0.trans_le hlo)) hρC hne
      (lt_of_lt_of_le hcρ_lo (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; gcongr))
      (calc ‖z / (ρ : ℂ)‖ = ‖z‖ / ρ := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
        _ ≤ 1 / ρ := by gcongr
        _ = ρ⁻¹ := one_div ρ
        _ < c⁻¹ := inv_strictAnti₀ hc0 hcr
        _ < q⁻¹ := by dsimp only [q]; exact inv_strictAnti₀ (by positivity) (by nlinarith))
  have hne_zp2 : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ p₂ → thetaE q (z / p₂) ≠ 0 := fun z hlo hhi hne =>
    schuster_thetaE_div_ne_zero hq0 hq1 (norm_pos_iff.mp (hc0.trans_le hlo)) hp₂_ne hne
      (calc q < c := by dsimp only [q]; nlinarith
        _ < ρ := hcr
        _ = c / (c / ρ) := by field_simp [hc0.ne', hρ0.ne']
        _ ≤ ‖z‖ / (c / ρ) := by gcongr
        _ = ‖z / p₂‖ := by rw [norm_div, hp₂_norm])
      (calc ‖z / p₂‖ = ‖z‖ / (c / ρ) := by rw [norm_div, hp₂_norm]
        _ ≤ 1 / (c / ρ) := by gcongr
        _ = ρ / c := by field_simp [hc0.ne', hρ0.ne']
        _ < 1 / c := by gcongr
        _ = c⁻¹ := one_div c
        _ < q⁻¹ := by dsimp only [q]; exact inv_strictAnti₀ (by positivity) (by nlinarith))
  have hne_zw0 : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ≠ w₀ → thetaE q (z / w₀) ≠ 0 := fun z hlo hhi hne =>
    schuster_thetaE_div_ne_zero hq0 hq1 (norm_pos_iff.mp (hc0.trans_le hlo)) hw₀_ne hne
      (hcρ_lo.trans_le (by rw [norm_div, hw₀_norm]; gcongr))
      (calc ‖z / w₀‖ = ‖z‖ / ρ := by rw [norm_div, hw₀_norm]
        _ ≤ 1 / ρ := by gcongr
        _ = ρ⁻¹ := one_div ρ
        _ < c⁻¹ := inv_strictAnti₀ hc0 hcr
        _ < q⁻¹ := by dsimp only [q]; exact inv_strictAnti₀ (by positivity) (by nlinarith))
  -- Boundary identities: |A(z)| = 1 on |z| = 1 and |z| = c; Q(z) ≥ 0 on |z| = 1; Q(z) ≤ 0 on |z| = c
  have hA_unit : ∀ z : ℂ, ‖z‖ = 1 → ‖A z‖ = 1 := fun _ hz =>
    schuster_A_unit hc0 hρ0 hq0 hq1 hu hz hcr hr1 hne_zρ hne_zp2
  have hA_c : ∀ z : ℂ, ‖z‖ = c → ‖A z‖ = 1 := fun _ hz =>
    schuster_A_c hc0 hρ0 rfl hq0 hq1 hu hz hcr hr1 hne_rz hne_cpz
  have hQ_unit_re : ∀ z : ℂ, ‖z‖ = 1 → Q z = ((‖Q z‖ : ℝ) : ℂ) := fun _ hz =>
    schuster_Q_unit_re hc0 hρ0 hq0 hq1 hu hz hcr hr1 hne_zw0
  have hQ_c_re : ∀ z : ℂ, ‖z‖ = c → Q z = -((‖Q z‖ : ℝ) : ℂ) := fun _ hz =>
    schuster_Q_c_re hc0 hρ0 rfl hq0 hq1 hu hz
  -- Compute exact positive residue R₀ = E(-ρ²/c) * E(-c) / ((thetaP q 1)² * E(ρ²)) > 0!
  obtain ⟨hE1_pos, hE1_eq⟩ := thetaE_neg_real_pos hq0 hq1 (show 0 < ρ ^ 2 / c by positivity)
  obtain ⟨hE2_pos, hE2_eq⟩ := thetaE_neg_real_pos hq0 hq1 hc0
  obtain ⟨hEt_pos, hEt_eq⟩ := thetaE_real_pos_of_mem_Ioo hq0 hq1 hqt_lo hqt_hi
  obtain ⟨hP1_pos, hP1_eq⟩ := thetaP_real_pos hq0.le hq1 zero_le_one (by simpa using (one_lt_inv₀ hq0).mpr hq1)
  set R₀ : ℝ := (thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))).re * (thetaE q (-(c : ℂ))).re /
    ((thetaP q 1).re ^ 2 * (thetaE q ((ρ ^ 2 : ℝ) : ℂ)).re)
  have hR₀_pos : 0 < R₀ := by
    dsimp only [R₀]
    exact div_pos (mul_pos hE1_pos hE2_pos) (mul_pos (sq_pos_of_pos (by simpa using hP1_pos)) hEt_pos)
  -- Evaluate Q numerator / denominator factors at w₀ = ρ * u
  have hw₀_p2 : w₀ / p₂ = -((ρ ^ 2 / c : ℝ) : ℂ) := by
    dsimp only [w₀, p₂]; push_cast; field_simp [hu_ne, hcC, hρC]
  have hcp2_w0 : conj p₂ * w₀ = -(c : ℂ) := by
    dsimp only [p₂, w₀]
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    have hcu : conj u * u = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    calc -((c / ρ : ℝ) : ℂ) * conj u * ((ρ : ℂ) * u)
        = -((c / ρ : ℝ) : ℂ) * (ρ : ℂ) * (conj u * u) := by ring
      _ = -(c : ℂ) := by rw [hcu, mul_one]; push_cast; field_simp [hρC]
  have hcw0_w0 : conj w₀ * w₀ = ((ρ ^ 2 : ℝ) : ℂ) := by
    dsimp only [w₀]
    simp only [map_mul, Complex.conj_ofReal]
    have hcu : conj u * u = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    calc (ρ : ℂ) * conj u * ((ρ : ℂ) * u) = (ρ : ℂ) ^ 2 * (conj u * u) := by ring
      _ = ((ρ ^ 2 : ℝ) : ℂ) := by rw [hcu, mul_one]; push_cast; rfl
  -- Derivative of z ↦ thetaE q (z / w₀) at w₀ is -(thetaP q 1)² / w₀
  have hd_zw0 : HasDerivAt (fun z : ℂ => thetaE q (z / w₀)) (-(thetaP q 1) ^ 2 / w₀) w₀ := by
    have hz : HasDerivAt (fun z : ℂ => z / w₀) (1 / w₀) w₀ := (hasDerivAt_id w₀).div_const w₀
    have hte : HasDerivAt (thetaE q) (-(thetaP q 1) ^ 2) (w₀ / w₀) := by
      rw [div_self hw₀_ne]; exact thetaE_deriv_one hq0.le hq1
    have h1 : HasDerivAt (thetaE q ∘ fun z : ℂ => z / w₀) (-(thetaP q 1) ^ 2 * (1 / w₀)) w₀ :=
      HasDerivAt.comp w₀ hte hz
    have h2 : (-(thetaP q 1) ^ 2 * (1 / w₀)) = -(thetaP q 1) ^ 2 / w₀ := by ring
    rw [h2] at h1; exact h1
  have hds_at_w0 : dslope (fun z : ℂ => thetaE q (z / w₀)) w₀ w₀ = -(thetaP q 1) ^ 2 / w₀ := by
    rw [dslope_same, hd_zw0.deriv]
  have hP1_eq' : thetaP q 1 = ((thetaP q 1).re : ℂ) := by simpa using hP1_eq
  have hP1_pos' : 0 < (thetaP q 1).re := by simpa using hP1_pos
  have hds_ne_on_ann : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 →
      dslope (fun z : ℂ => thetaE q (z / w₀)) w₀ z ≠ 0 := by
    intro z hlo hhi
    by_cases heq : z = w₀
    · subst heq; rw [hds_at_w0]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by rw [hP1_eq']; exact Complex.ofReal_ne_zero.mpr hP1_pos'.ne'))) hw₀_ne
    · rw [dslope_of_ne _ heq, slope_def_field, show thetaE q (w₀ / w₀) = 0 by rw [div_self hw₀_ne, thetaE_one], sub_zero]
      exact div_ne_zero (hne_zw0 z hlo hhi heq) (sub_ne_zero.mpr heq)
  -- Apply annulus_simple_pole to Q(z) / z = HQ(z) / (z - w₀) on [c+ε, 1-ε]!
  set HQ : ℂ → ℂ := fun z =>
    -(thetaE q (z / p₂) * thetaE q (conj p₂ * z)) /
      (z * dslope (fun z : ℂ => thetaE q (z / w₀)) w₀ z * thetaE q (conj w₀ * z))
  have hHQ_val_w0 : HQ w₀ = (R₀ : ℂ) := by
    dsimp only [HQ]
    rw [hw₀_p2, hcp2_w0, hcw0_w0, hds_at_w0, hE1_eq, hE2_eq, hEt_eq, hP1_eq']
    have h3 : (thetaE q ((ρ ^ 2 : ℝ) : ℂ)).re ≠ 0 := hEt_pos.ne'
    have h4 : (thetaP q 1).re ≠ 0 := hP1_pos'.ne'
    dsimp only [R₀]
    push_cast
    field_simp [hw₀_ne, Complex.ofReal_ne_zero.mpr h3, Complex.ofReal_ne_zero.mpr h4]
  have hHQ_eq_Q : ∀ z : ℂ, z ≠ w₀ → HQ z / (z - w₀) = Q z / z := by
    intro z hne
    dsimp only [HQ, Q]
    rw [dslope_of_ne _ hne, slope_def_field, show thetaE q (w₀ / w₀) = 0 by rw [div_self hw₀_ne, thetaE_one], sub_zero]
    have : z - w₀ ≠ 0 := sub_ne_zero.mpr hne
    field_simp [this]
  -- Holomorphic domain for HQ: open annulus (0, ∞) minus zeros of dslope(E(·/w₀), w₀) and E(conj w₀ ·)
  set UQ : Set ℂ := {z : ℂ | z ≠ 0 ∧ dslope (fun z => thetaE q (z / w₀)) w₀ z ≠ 0 ∧ thetaE q (conj w₀ * z) ≠ 0}
  have hds_diff_nz : DifferentiableOn ℂ (dslope (fun z : ℂ => thetaE q (z / w₀)) w₀) ({0}ᶜ : Set ℂ) := by
    refine (Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds hw₀_ne)).mpr ?_
    intro z hz
    exact ((thetaE_differentiableAt hq0.le hq1 (div_ne_zero hz hw₀_ne)).comp z
      (differentiableAt_id.div_const w₀)).differentiableWithinAt
  have hUQ_open : IsOpen UQ := by
    have h1 : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    have h2 : ContinuousOn (dslope (fun z : ℂ => thetaE q (z / w₀)) w₀) ({0}ᶜ : Set ℂ) := hds_diff_nz.continuousOn
    have h3 : ContinuousOn (fun z : ℂ => thetaE q (conj w₀ * z)) ({0}ᶜ : Set ℂ) :=
      (thetaE_differentiableOn hq0.le hq1).continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun z hz => mul_ne_zero ((map_ne_zero _).mpr hw₀_ne) hz
    have hset : UQ = {z ∈ ({0}ᶜ : Set ℂ) | dslope (fun z => thetaE q (z / w₀)) w₀ z ≠ 0} ∩
        {z ∈ ({0}ᶜ : Set ℂ) | thetaE q (conj w₀ * z) ≠ 0} := by
      ext z; simp [UQ]; tauto
    rw [hset]
    exact (h2.isOpen_inter_preimage h1 isOpen_compl_singleton).inter
      (h3.isOpen_inter_preimage h1 isOpen_compl_singleton)
  have hUQ_sub : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → z ∈ UQ := fun z hlo hhi =>
    ⟨norm_pos_iff.mp (hc0.trans_le hlo), hds_ne_on_ann z hlo hhi, hne_cwz z hlo hhi⟩
  have hHQ_diff : DifferentiableOn ℂ HQ UQ := by
    intro z hz
    have hnum : DifferentiableAt ℂ (fun w => -(thetaE q (w / p₂) * thetaE q (conj p₂ * w))) z := by
      have ha1 : DifferentiableAt ℂ (fun w : ℂ => thetaE q (w / p₂)) z :=
        DifferentiableAt.comp (g := thetaE q) (f := fun w : ℂ => w / p₂) z
          (thetaE_differentiableAt hq0.le hq1 (div_ne_zero hz.1 hp₂_ne))
          (differentiableAt_id.div_const p₂)
      have ha2 : DifferentiableAt ℂ (fun w : ℂ => thetaE q (conj p₂ * w)) z :=
        DifferentiableAt.comp (g := thetaE q) (f := fun w : ℂ => conj p₂ * w) z
          (thetaE_differentiableAt hq0.le hq1 (mul_ne_zero ((map_ne_zero _).mpr hp₂_ne) hz.1))
          ((differentiableAt_const _).mul differentiableAt_id)
      exact (ha1.mul ha2).neg
    have hden : DifferentiableAt ℂ (fun w => w * dslope (fun t => thetaE q (t / w₀)) w₀ w * thetaE q (conj w₀ * w)) z := by
      have hb1 := differentiableAt_id.mul (hds_diff_nz.differentiableAt (isOpen_compl_singleton.mem_nhds hz.1))
      have hb2 : DifferentiableAt ℂ (fun w : ℂ => thetaE q (conj w₀ * w)) z :=
        (thetaE_differentiableAt hq0.le hq1 (mul_ne_zero ((map_ne_zero _).mpr hw₀_ne) hz.1)).comp z
          ((differentiableAt_const _).mul differentiableAt_id)
      exact hb1.mul hb2
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero hz.1 hz.2.1) hz.2.2)).differentiableWithinAt
  -- Exact boundary identity for 2π * R₀!
  have hres_Q : (∮ z in C(0, 1), Q z / z) - (∮ z in C(0, c), Q z / z) = 2 * (Real.pi : ℂ) * Complex.I * (R₀ : ℂ) := by
    have h := annulus_simple_pole hc0 (by rw [hw₀_norm]; exact hcr) (by rw [hw₀_norm]; exact hr1) hUQ_open hUQ_sub hHQ_diff
    have hcongr1 : (∮ z in C(0, 1), HQ z / (z - w₀)) = (∮ z in C(0, 1), Q z / z) :=
      circleIntegral.integral_congr zero_le_one fun z hz =>
        hHQ_eq_Q z (by intro heq; subst heq; simp only [Metric.mem_sphere, dist_zero_right] at hz; linarith)
    have hcongr2 : (∮ z in C(0, c), HQ z / (z - w₀)) = (∮ z in C(0, c), Q z / z) :=
      circleIntegral.integral_congr hc0.le fun z hz =>
        hHQ_eq_Q z (by intro heq; subst heq; simp only [Metric.mem_sphere, dist_zero_right] at hz; linarith)
    rw [hcongr1, hcongr2, hHQ_val_w0] at h; exact h
  have hQ_int_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q (Complex.exp (Complex.I * (θ : ℂ)))‖) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) =
      2 * Real.pi * R₀ := by
    have hcir_Q : ∀ r : ℝ, 0 < r → (∮ z in C(0, r), Q z / z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), Q ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      intro r hr; rw [circleIntegral]; simp only [zero_add, circleMap, deriv_circleMap]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have he_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring, smul_eq_mul]
      field_simp [hrC, he_ne]
    rw [hcir_Q 1 zero_lt_one, hcir_Q c hc0] at hres_Q
    have hcancel : (∫ θ in (0 : ℝ)..(2 * Real.pi), Q (Complex.exp (Complex.I * (θ : ℂ)))) -
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Q ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
        (2 * Real.pi * R₀ : ℂ) := by
      have h1 : Complex.I * ((∫ θ in (0 : ℝ)..(2 * Real.pi), Q (Complex.exp (Complex.I * (θ : ℂ)))) -
          (∫ θ in (0 : ℝ)..(2 * Real.pi), Q ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
          Complex.I * (2 * (Real.pi : ℂ) * (R₀ : ℂ)) := by
        simpa [mul_sub, mul_comm, mul_left_comm, mul_assoc] using hres_Q
      exact (mul_left_cancel₀ Complex.I_ne_zero h1).trans (by ring)
    have hpt1 : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        Q (Complex.exp (Complex.I * (θ : ℂ))) = ((‖Q (Complex.exp (Complex.I * (θ : ℂ)))‖ : ℝ) : ℂ) :=
      fun θ _ => hQ_unit_re _ (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
    have hpt2 : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        Q ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = -((‖Q ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℝ) : ℂ) :=
      fun θ _ => hQ_c_re _ (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [intervalIntegral.integral_congr hpt1, intervalIntegral.integral_congr hpt2,
      intervalIntegral.integral_neg, sub_neg_eq_add,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal] at hcancel
    exact_mod_cast hcancel
  -- Apply annulus_simple_pole to φ(z) * Q(z) / (z * A(z)) = Hφ(z) / (z - w₀) on [c+ε, 1-ε]
  set Hφ : ℂ → ℂ := fun z => dslope φ (ρ : ℂ) z *
    (-(thetaE q ((ρ : ℂ) * z) * thetaE q (conj p₂ * z) ^ 2)) /
    ((c : ℂ) * dslope (fun t : ℂ => thetaE q (t / (ρ : ℂ))) (ρ : ℂ) z *
      dslope (fun t : ℂ => thetaE q (t / w₀)) w₀ z * thetaE q (conj w₀ * z))
  have hHφ_eq : ∀ z ∈ annulus c, z ≠ (ρ : ℂ) → z ≠ w₀ → z ≠ p₂ →
      Hφ z / (z - w₀) = φ z * Q z / (z * A z) := by
    intro z hz hne_ρ hne_w0 hne_p2_pt
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hc0.trans hz.1)
    dsimp only [Hφ, Q, A]
    rw [dslope_of_ne φ hne_ρ, slope_def_field, hφ_zero, sub_zero,
      dslope_of_ne (fun t : ℂ => thetaE q (t / (ρ : ℂ))) hne_ρ, slope_def_field,
      show thetaE q ((ρ : ℂ) / (ρ : ℂ)) = 0 by rw [div_self hρC, thetaE_one], sub_zero,
      dslope_of_ne (fun t : ℂ => thetaE q (t / w₀)) hne_w0, slope_def_field,
      show thetaE q (w₀ / w₀) = 0 by rw [div_self hw₀_ne, thetaE_one], sub_zero]
    have h_sρ : z - (ρ : ℂ) ≠ 0 := sub_ne_zero.mpr hne_ρ
    have h_sw0 : z - w₀ ≠ 0 := sub_ne_zero.mpr hne_w0
    have h_ezρ : thetaE q (z / (ρ : ℂ)) ≠ 0 := hne_zρ z hz.1.le hz.2.le hne_ρ
    have h_ezw0 : thetaE q (z / w₀) ≠ 0 := hne_zw0 z hz.1.le hz.2.le hne_w0
    have h_ecpz : thetaE q (conj p₂ * z) ≠ 0 := hne_cpz z hz.1.le hz.2.le
    have h_ecwz : thetaE q (conj w₀ * z) ≠ 0 := hne_cwz z hz.1.le hz.2.le
    have h_erz : thetaE q ((ρ : ℂ) * z) ≠ 0 := hne_rz z hz.1.le hz.2.le
    have h_ezp2 : thetaE q (z / p₂) ≠ 0 := hne_zp2 z hz.1.le hz.2.le hne_p2_pt
    field_simp [hz_ne, hcC, h_sρ, h_sw0, h_ezρ, h_ezw0, h_ecpz, h_ecwz, h_erz, h_ezp2]
  -- Evaluate Hφ(w₀) = φ(w₀) * R₀ / A(w₀)
  have hHφ_w0_norm : ‖Hφ w₀‖ = ‖φ w₀‖ * R₀ / ‖A w₀‖ :=
    schuster_Hφ_w0_norm hc0 hcr hr1 rfl hφ_zero hu hu1
      hE1_pos hE1_eq hE2_pos hE2_eq hEt_pos hEt_eq hP1_pos' hP1_eq' rfl hR₀_pos
  -- Rewrite A(w₀) norm for the final inequality.
  have hA_w0_norm : ‖A w₀‖ =
      (c / ρ) * (‖thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))‖ / ‖thetaE q (-(c : ℂ))‖) *
        (‖thetaE q u‖ / ‖thetaE q ((ρ ^ 2 : ℝ) * u)‖) := by
    dsimp only [A]
    rw [show w₀ / (ρ : ℂ) = u by dsimp only [w₀]; field_simp [hρC],
      hw₀_p2, hcp2_w0, show (ρ : ℂ) * w₀ = ((ρ ^ 2 : ℝ) : ℂ) * u by dsimp only [w₀]; push_cast; ring]
    simp only [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le, hw₀_norm]
    ring
  rw [← hA_w0_norm]
  -- For any small ε > 0 with c + ε < ρ < 1 - ε, apply annulus_simple_pole to Hφ / (z - w₀)
  have hds_ρ_diff : DifferentiableOn ℂ (dslope (fun t : ℂ => thetaE q (t / (ρ : ℂ))) (ρ : ℂ)) ({0}ᶜ : Set ℂ) := by
    refine (Complex.differentiableOn_dslope (isOpen_compl_singleton.mem_nhds hρC)).mpr ?_
    intro z hz
    exact ((thetaE_differentiableAt hq0.le hq1 (div_ne_zero hz hρC)).comp z
      (differentiableAt_id.div_const (ρ : ℂ))).differentiableWithinAt
  have hds_ρ_ne : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 →
      dslope (fun t : ℂ => thetaE q (t / (ρ : ℂ))) (ρ : ℂ) z ≠ 0 := by
    intro z hlo hhi
    by_cases heq : z = (ρ : ℂ)
    · subst heq
      have hd : HasDerivAt (fun t : ℂ => thetaE q (t / (ρ : ℂ))) (-(thetaP q 1) ^ 2 / (ρ : ℂ)) (ρ : ℂ) := by
        have hte : HasDerivAt (thetaE q) (-(thetaP q 1) ^ 2) ((ρ : ℂ) / (ρ : ℂ)) := by
          rw [div_self hρC]; exact thetaE_deriv_one hq0.le hq1
        have h1 : HasDerivAt (thetaE q ∘ fun t : ℂ => t / (ρ : ℂ)) (-(thetaP q 1) ^ 2 * (1 / (ρ : ℂ))) (ρ : ℂ) :=
          HasDerivAt.comp (ρ : ℂ) hte ((hasDerivAt_id (ρ : ℂ)).div_const (ρ : ℂ))
        have h2 : -(thetaP q 1) ^ 2 * (1 / (ρ : ℂ)) = -(thetaP q 1) ^ 2 / (ρ : ℂ) := by ring
        rw [h2] at h1; exact h1
      rw [dslope_same, hd.deriv]
      exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (by rw [hP1_eq']; exact Complex.ofReal_ne_zero.mpr hP1_pos'.ne'))) hρC
    · rw [dslope_of_ne _ heq, slope_def_field, show thetaE q ((ρ : ℂ) / (ρ : ℂ)) = 0 by rw [div_self hρC, thetaE_one], sub_zero]
      exact div_ne_zero (hne_zρ z hlo hhi heq) (sub_ne_zero.mpr heq)
  set Uφ : Set ℂ := annulus c ∩ {z : ℂ |
    dslope (fun t : ℂ => thetaE q (t / (ρ : ℂ))) (ρ : ℂ) z ≠ 0 ∧
    dslope (fun t : ℂ => thetaE q (t / w₀)) w₀ z ≠ 0 ∧
    thetaE q (conj w₀ * z) ≠ 0}
  have hann_open : IsOpen (annulus c) := by
    have : annulus c = Metric.ball (0 : ℂ) 1 ∩ (Metric.closedBall (0 : ℂ) c)ᶜ := by
      ext z; simp [annulus, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]
    rw [this]; exact Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
  have hUφ_open : IsOpen Uφ := by
    have hsub0 : annulus c ⊆ ({0}ᶜ : Set ℂ) := fun z hz => norm_pos_iff.mp (hc0.trans hz.1)
    have h1 := hds_ρ_diff.continuousOn.mono hsub0
    have h2 := hds_diff_nz.continuousOn.mono hsub0
    have h3 : ContinuousOn (fun z : ℂ => thetaE q (conj w₀ * z)) (annulus c) :=
      (thetaE_differentiableOn hq0.le hq1).continuousOn.comp (continuous_const.mul continuous_id).continuousOn
        fun z hz => mul_ne_zero ((map_ne_zero _).mpr hw₀_ne) (hsub0 hz)
    have hset : Uφ = ({z ∈ annulus c | dslope (fun t => thetaE q (t / (ρ : ℂ))) (ρ : ℂ) z ≠ 0} ∩
        {z ∈ annulus c | dslope (fun t => thetaE q (t / w₀)) w₀ z ≠ 0}) ∩
        {z ∈ annulus c | thetaE q (conj w₀ * z) ≠ 0} := by
      ext z; simp [Uφ]; tauto
    rw [hset]
    exact ((h1.isOpen_inter_preimage hann_open isOpen_compl_singleton).inter
      (h2.isOpen_inter_preimage hann_open isOpen_compl_singleton)).inter
      (h3.isOpen_inter_preimage hann_open isOpen_compl_singleton)
  have hHφ_diff : DifferentiableOn ℂ Hφ Uφ := by
    intro z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hc0.trans hz.1.1)
    have hρ_mem : (ρ : ℂ) ∈ annulus c := by
      show c < ‖(ρ : ℂ)‖ ∧ ‖(ρ : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact ⟨hcr, hr1⟩
    have hdsφ : DifferentiableAt ℂ (dslope φ (ρ : ℂ)) z :=
      ((Complex.differentiableOn_dslope (hann_open.mem_nhds hρ_mem)).mpr hφ_diff).differentiableAt
        (hann_open.mem_nhds hz.1)
    have hnum : DifferentiableAt ℂ (fun w => dslope φ (ρ : ℂ) w *
        (-(thetaE q ((ρ : ℂ) * w) * thetaE q (conj p₂ * w) ^ 2))) z :=
      hdsφ.mul ((((thetaE_differentiableAt hq0.le hq1 (mul_ne_zero hρC hz_ne)).comp z
        (differentiableAt_const _ |>.mul differentiableAt_id)).mul
        (((thetaE_differentiableAt hq0.le hq1 (mul_ne_zero ((map_ne_zero _).mpr hp₂_ne) hz_ne)).comp z
          (differentiableAt_const _ |>.mul differentiableAt_id)).pow 2)).neg)
    have hden : DifferentiableAt ℂ (fun w => (c : ℂ) * dslope (fun t => thetaE q (t / (ρ : ℂ))) (ρ : ℂ) w *
        dslope (fun t => thetaE q (t / w₀)) w₀ w * thetaE q (conj w₀ * w)) z :=
      (((differentiableAt_const (c : ℂ)).mul (hds_ρ_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hz_ne))).mul
        (hds_diff_nz.differentiableAt (isOpen_compl_singleton.mem_nhds hz_ne))).mul
        ((thetaE_differentiableAt hq0.le hq1 (mul_ne_zero ((map_ne_zero _).mpr hw₀_ne) hz_ne)).comp z
          (differentiableAt_const _ |>.mul differentiableAt_id))
    exact (hnum.div hden (mul_ne_zero (mul_ne_zero (mul_ne_zero hcC hz.2.1) hz.2.2.1) hz.2.2.2)).differentiableWithinAt
  set ε₀ : ℝ := min (min (ρ - c) (1 - ρ)) (min (c / ρ - c) (1 - c / ρ)) / 2
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    exact half_pos (lt_min (lt_min (sub_pos.mpr hcr) (sub_pos.mpr hr1))
      (lt_min (sub_pos.mpr (by rw [lt_div_iff₀ hρ0]; nlinarith)) (sub_pos.mpr hcρ_hi)))
  have hε₀_le1 : 2 * ε₀ ≤ 1 - ρ := by
    dsimp only [ε₀]
    linarith [min_le_left (min (ρ - c) (1 - ρ)) (min (c / ρ - c) (1 - c / ρ)),
      min_le_right (ρ - c) (1 - ρ)]
  have hε₀_le2 : 2 * ε₀ ≤ ρ - c := by
    dsimp only [ε₀]
    linarith [min_le_left (min (ρ - c) (1 - ρ)) (min (c / ρ - c) (1 - c / ρ)),
      min_le_left (ρ - c) (1 - ρ)]
  have hε₀_le3 : 2 * ε₀ ≤ 1 - c / ρ := by
    dsimp only [ε₀]
    linarith [min_le_right (min (ρ - c) (1 - ρ)) (min (c / ρ - c) (1 - c / ρ)),
      min_le_right (c / ρ - c) (1 - c / ρ)]
  have hε₀_le4 : 2 * ε₀ ≤ c / ρ - c := by
    dsimp only [ε₀]
    linarith [min_le_right (min (ρ - c) (1 - ρ)) (min (c / ρ - c) (1 - c / ρ)),
      min_le_left (c / ρ - c) (1 - c / ρ)]
  have hε₀_lt1 : ε₀ < 1 - ρ := by linarith
  have hε₀_lt2 : ε₀ < ρ - c := by linarith
  have hε₀_lt3 : ε₀ < 1 - c / ρ := by linarith
  have hε₀_lt4 : ε₀ < c / ρ - c := by linarith
  -- Bound on 2π * ‖Hφ w₀‖ for every 0 < ε < ε₀
  have hbd_ε : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      2 * Real.pi * ‖Hφ w₀‖ ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖Q (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
          ‖A (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖Q (((c + ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
          ‖A (((c + ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by
    intro ε hε_pos hε_lt
    have h1_ε : ρ < 1 - ε := by linarith
    have hc_ε : c + ε < ρ := by linarith
    have hc_ε_pos : 0 < c + ε := by linarith
    have hres := annulus_simple_pole hc_ε_pos (by rwa [hw₀_norm]) (by rwa [hw₀_norm]) hUφ_open
      (fun z hlo hhi => ⟨⟨by linarith, by linarith⟩,
        hds_ρ_ne z (by linarith) (by linarith),
        hds_ne_on_ann z (by linarith) (by linarith),
        hne_cwz z (by linarith) (by linarith)⟩)
      hHφ_diff
    have hnorm_res : 2 * Real.pi * ‖Hφ w₀‖ =
        ‖(∮ z in C(0, 1 - ε), Hφ z / (z - w₀)) - (∮ z in C(0, c + ε), Hφ z / (z - w₀))‖ := by
      rw [hres, norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hcir_bd : ∀ r : ℝ, c < r → r < 1 → r ≠ ρ → r ≠ c / ρ →
        ‖∮ z in C(0, r), Hφ z / (z - w₀)‖ ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖Q ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
            ‖A ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := fun r hr_lo hr_hi hr_ne hr_p2 =>
      schuster_circle_bound hc0 hρ0 hq0 hq1 hr_lo hr_hi hr_ne hr_p2 hw₀_norm hp₂_norm hw₀_ne hp₂_ne
        hφ_bd hHφ_diff
        (fun z hlo hhi => ⟨⟨hlo, hhi⟩, hds_ρ_ne z hlo.le hhi.le, hds_ne_on_ann z hlo.le hhi.le,
          hne_cwz z hlo.le hhi.le⟩)
        hHφ_eq hne_rz hne_cpz hne_cwz hne_zρ hne_zw0 hne_zp2
    rw [hnorm_res]
    exact (norm_sub_le _ _).trans (add_le_add
      (hcir_bd (1 - ε) (by linarith) (by linarith) h1_ε.ne' (by linarith))
      (hcir_bd (c + ε) (by linarith) (by linarith) hc_ε.ne (by linarith)))
  -- Take ε → 0⁺ along (𝓝[>] 0) using dominated convergence on the compact boundary strips.
  have hQA_cont := schuster_qa_continuousOn hc0 hρ0 hq0 hq1 hε₀_pos hw₀_norm hp₂_norm hw₀_ne hp₂_ne
    hne_rz hne_cpz hne_cwz hne_zρ hne_zw0 hne_zp2
  have ht1 := schuster_bdry_tendsto hc0 hcr hr1 (Or.inl rfl) hQA_cont hA_unit
    (s := fun ε : ℝ => 1 - ε)
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))))
    (by filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
        have h1 : 0 < ε := hε.1; have h2 : ε < ε₀ := hε.2
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith)
    hε₀_lt1 hε₀_lt2 hε₀_lt3 hε₀_lt4
  have ht2 := schuster_bdry_tendsto hc0 hcr hr1 (Or.inr rfl) hQA_cont hA_c
    (s := fun ε : ℝ => c + ε)
    (by simpa using ((tendsto_const_nhds (x := c)).add (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ))))))
    (by filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
        have h1 : 0 < ε := hε.1; have h2 : ε < ε₀ := hε.2
        refine ⟨by linarith, by linarith, ?_, ?_⟩
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith)]; linarith)
    hε₀_lt1 hε₀_lt2 hε₀_lt3 hε₀_lt4
  have hlim_le : 2 * Real.pi * ‖Hφ w₀‖ ≤
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q (Complex.exp (Complex.I * (θ : ℂ)))‖) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q ((c : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by
    have ht1' : Tendsto (fun ε : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖Q (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ /
        ‖A (((1 - ε : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) (𝓝[>] 0)
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q (Complex.exp (Complex.I * (θ : ℂ)))‖)) := by
      simpa only [Complex.ofReal_one, one_mul] using ht1
    exact ge_of_tendsto (ht1'.add ht2) (by
      filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      exact hbd_ε ε hε.1 hε.2)
  rw [hQ_int_eq, hHφ_w0_norm] at hlim_le
  have hA_w0_pos : 0 < ‖A w₀‖ := by
    rw [hA_w0_norm]
    have hEu_ne : thetaE q u ≠ 0 := by
      intro hz; obtain ⟨k, hk⟩ := (thetaE_eq_zero_iff hq0 hq1 hu_ne).mp hz
      have hn : (1 : ℝ) = q ^ k := by rw [← hu, hk, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have hk0 : k = 0 := by
        by_contra hne0; rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show k ≤ -1 by omega)
          rw [zpow_neg_one] at this; linarith [(one_lt_inv₀ hq0).mpr hq1]
        · have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le (show 1 ≤ k by omega)
          rw [zpow_one] at this; linarith
      subst hk0; rw [zpow_zero] at hk; exact hu1 hk
    have hEru_ne : thetaE q ((ρ ^ 2 : ℝ) * u) ≠ 0 :=
      thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1
        (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, mul_one]; exact hqt_lo)
        (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hu, mul_one]; exact hqt_hi)
    have h1 : 0 < ‖thetaE q (-((ρ ^ 2 / c : ℝ) : ℂ))‖ :=
      norm_pos_iff.mpr (by rw [hE1_eq]; exact Complex.ofReal_ne_zero.mpr hE1_pos.ne')
    have h2 : 0 < ‖thetaE q (-(c : ℂ))‖ :=
      norm_pos_iff.mpr (by rw [hE2_eq]; exact Complex.ofReal_ne_zero.mpr hE2_pos.ne')
    have h3 : 0 < ‖thetaE q u‖ := norm_pos_iff.mpr hEu_ne
    have h4 : 0 < ‖thetaE q ((ρ ^ 2 : ℝ) * u)‖ := norm_pos_iff.mpr hEru_ne
    positivity
  have h2πR : 0 < 2 * Real.pi * R₀ := by positivity
  have : 2 * Real.pi * R₀ * (‖φ w₀‖ / ‖A w₀‖) ≤ 2 * Real.pi * R₀ * 1 := by
    calc 2 * Real.pi * R₀ * (‖φ w₀‖ / ‖A w₀‖) = 2 * Real.pi * (‖φ w₀‖ * R₀ / ‖A w₀‖) := by ring
      _ ≤ 2 * Real.pi * R₀ := hlim_le
      _ = 2 * Real.pi * R₀ * 1 := by ring
  have hdiv : ‖φ w₀‖ / ‖A w₀‖ ≤ 1 := le_of_mul_le_mul_left this h2πR
  exact (div_le_one hA_w0_pos).mp hdiv

/-! ### 3. The Two Theta Identities (Wikström 2026, Lemma 4.2) -/

/-- Exact vanishing of the theta quadratic relation for all `z ≠ 0` and `x ≠ 0`:
`E(-1)² E(x z) E(x / z) = E(-x)² E(z) E(1 / z) + E(x)² E(-z) E(-1 / z)`. -/
theorem theta_id_quad {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x z : ℂ} (hx : x ≠ 0) (hz : z ≠ 0) :
    thetaE q (-1) ^ 2 * thetaE q (x * z) * thetaE q (x / z) =
      thetaE q (-x) ^ 2 * thetaE q z * thetaE q z⁻¹ +
      thetaE q x ^ 2 * thetaE q (-z) * thetaE q (-z)⁻¹ := by
  set F : ℂ → ℂ := fun w =>
    thetaE q (-1) ^ 2 * thetaE q (x * w) * thetaE q (x / w) -
    thetaE q (-x) ^ 2 * thetaE q w * thetaE q w⁻¹ -
    thetaE q x ^ 2 * thetaE q (-w) * thetaE q (-w)⁻¹
  suffices hF0 : F z = 0 by dsimp only [F] at hF0; linear_combination hF0
  have hF_diff : DifferentiableOn ℂ F ({0}ᶜ : Set ℂ) := by
    intro w hw
    have he : ∀ (g : ℂ → ℂ), DifferentiableAt ℂ g w → g w ≠ 0 → DifferentiableAt ℂ (fun t => thetaE q (g t)) w :=
      fun g hg hne => (thetaE_differentiableAt hq0.le hq1 hne).comp w hg
    have hd1 : DifferentiableAt ℂ (fun t => thetaE q (-1) ^ 2 * thetaE q (x * t) * thetaE q (x / t)) w :=
      ((he (fun t => x * t) ((differentiableAt_const x).mul differentiableAt_id) (mul_ne_zero hx hw)).const_mul _).mul
        (he (fun t => x / t) ((differentiableAt_const x).div differentiableAt_id hw) (div_ne_zero hx hw))
    have hd2 : DifferentiableAt ℂ (fun t => thetaE q (-x) ^ 2 * thetaE q t * thetaE q t⁻¹) w :=
      ((he id differentiableAt_id hw).const_mul _).mul
        (he Inv.inv (differentiableAt_inv hw) (inv_ne_zero hw))
    have hd3 : DifferentiableAt ℂ (fun t => thetaE q x ^ 2 * thetaE q (-t) * thetaE q (-t)⁻¹) w :=
      ((he Neg.neg differentiableAt_id.neg (neg_ne_zero.mpr hw)).const_mul _).mul
        (he (fun t => (-t)⁻¹) ((differentiableAt_inv (neg_ne_zero.mpr hw)).comp w differentiableAt_id.neg)
          (inv_ne_zero (neg_ne_zero.mpr hw)))
    exact ((hd1.sub hd2).sub hd3).differentiableWithinAt
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hpair_q : ∀ (a w : ℂ), a ≠ 0 → w ≠ 0 →
      thetaE q (a * ((q : ℂ) * w)) * thetaE q (a / ((q : ℂ) * w)) =
        ((q : ℂ) * w ^ 2)⁻¹ * (thetaE q (a * w) * thetaE q (a / w)) := by
    intro a w ha hw
    have h1 : thetaE q (a * ((q : ℂ) * w)) = -thetaE q (a * w) / (a * w) := by
      rw [show a * ((q : ℂ) * w) = (q : ℂ) * (a * w) by ring]
      exact thetaE_mul_q hq0 hq1 (mul_ne_zero ha hw)
    have h2 : thetaE q (a / ((q : ℂ) * w)) = -(a / ((q : ℂ) * w)) * thetaE q (a / w) := by
      have hne : a / ((q : ℂ) * w) ≠ 0 := div_ne_zero ha (mul_ne_zero hqC hw)
      have hm := thetaE_mul_q hq0 hq1 hne
      rw [show (q : ℂ) * (a / ((q : ℂ) * w)) = a / w by field_simp [hqC, hw]] at hm
      rw [hm]; field_simp [hne]
    rw [h1, h2]; field_simp [ha, hw, hqC]
  have hF_q : ∀ w : ℂ, w ≠ 0 → F ((q : ℂ) * w) = ((q : ℂ) * w ^ 2)⁻¹ * F w := by
    intro w hw
    dsimp only [F]
    have h1 := hpair_q x w hx hw
    have h2 : thetaE q ((q : ℂ) * w) * thetaE q ((q : ℂ) * w)⁻¹ =
        ((q : ℂ) * w ^ 2)⁻¹ * (thetaE q w * thetaE q w⁻¹) := by
      simpa [one_mul, one_div] using hpair_q 1 w one_ne_zero hw
    have h3 : thetaE q (-((q : ℂ) * w)) * thetaE q (-((q : ℂ) * w))⁻¹ =
        ((q : ℂ) * w ^ 2)⁻¹ * (thetaE q (-w) * thetaE q (-w)⁻¹) := by
      simpa [neg_one_mul, neg_div, one_div, inv_neg] using hpair_q (-1) w (by norm_num) hw
    linear_combination thetaE q (-1) ^ 2 * h1 - thetaE q (-x) ^ 2 * h2 - thetaE q x ^ 2 * h3
  have hF_inv : ∀ w : ℂ, F w⁻¹ = F w := by
    intro w; dsimp only [F]
    rw [inv_inv, show x * w⁻¹ = x / w by rw [div_eq_mul_inv],
      show x / w⁻¹ = x * w by rw [div_inv_eq_mul],
      show (-w⁻¹)⁻¹ = -w by simp, show -w⁻¹ = (-w)⁻¹ by simp]
    ring
  have hF_one : F 1 = 0 := by
    dsimp only [F]
    rw [mul_one, div_one, inv_one, thetaE_one, inv_neg, inv_one]; ring
  have hF_neg_one : F (-1) = 0 := by
    dsimp only [F]
    rw [mul_neg_one, div_neg, div_one, neg_neg, inv_neg, inv_one, thetaE_one]; ring
  -- Laurent coefficients a n = (1/2π) ∫_0^{2π} F(r e^{iθ}) (r e^{iθ})^{-n} dθ (independent of r > 0!)
  set a : ℤ → ℂ := fun n =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      F (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))
  have ha_rad : ∀ (n : ℤ) (r : ℝ), 0 < r →
      a n = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n) := by
    intro n r hr
    set G : ℂ → ℂ := fun w => F w * w ^ (-(n + 1))
    have hG_diff : DifferentiableOn ℂ G ({0}ᶜ : Set ℂ) := by
      intro w hw
      exact ((hF_diff.differentiableAt (isOpen_compl_singleton.mem_nhds hw)).mul
        ((differentiableAt_zpow (m := -(n + 1))).mpr (Or.inl hw))).differentiableWithinAt
    have hcir_eq : ∀ s : ℝ, 0 < s →
        (∮ w in C(0, s), G w) = Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            ((s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n) := by
      intro s hs; rw [circleIntegral]; simp only [zero_add, circleMap, deriv_circleMap, G]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      set w := (s : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Complex.exp_ne_zero _)
      rw [show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring, smul_eq_mul]
      have hzp : w * w ^ (-(n + 1)) = w ^ (-n) := by
        calc w * w ^ (-(n + 1)) = w ^ (1 : ℤ) * w ^ (-(n + 1)) := by rw [zpow_one]
          _ = w ^ (1 + -(n + 1)) := (zpow_add₀ hw_ne 1 (-(n + 1))).symm
          _ = w ^ (-n) := by congr 1; omega
      calc w * Complex.I * (F w * w ^ (-(n + 1))) = Complex.I * (F w * (w * w ^ (-(n + 1)))) := by ring
        _ = Complex.I * (F w * w ^ (-n)) := by rw [hzp]
    have hceq : (∮ w in C(0, r), G w) = (∮ w in C(0, 1), G w) := by
      rcases le_total 1 r with h1r | hr1
      · exact annulus_cauchy_eq zero_lt_one h1r isOpen_compl_singleton
          (fun w hlo _ => norm_pos_iff.mp (zero_lt_one.trans_le hlo)) hG_diff
      · exact (annulus_cauchy_eq hr hr1 isOpen_compl_singleton
          (fun w hlo _ => norm_pos_iff.mp (hr.trans_le hlo)) hG_diff).symm
    rw [hcir_eq r hr, hcir_eq 1 zero_lt_one] at hceq
    have hcancel := mul_left_cancel₀ Complex.I_ne_zero hceq
    have ha_eq : a n = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          ((1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n) := by
      dsimp only [a]; congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [one_mul]; rw [← Complex.exp_int_mul]; congr 2; push_cast; ring
    rw [ha_eq]; simpa only [Complex.ofReal_one] using congrArg (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ·) hcancel.symm
  -- Functional equation: a (n + 2) = q^(n + 1) * a n
  have ha_step : ∀ n : ℤ, a (n + 2) = (q : ℂ) ^ (n + 1) * a n := by
    intro n
    have hr := ha_rad n q hq0
    have hl : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        F ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ (-n) =
        (q : ℂ) ^ (-(n + 1)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (-Complex.I * ((n + 2 : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      set e := Complex.exp (Complex.I * (θ : ℂ))
      have he_ne : e ≠ 0 := Complex.exp_ne_zero _
      rw [hF_q e he_ne, mul_zpow]
      have hz1 : (q : ℂ)⁻¹ * (q : ℂ) ^ (-n) = (q : ℂ) ^ (-(n + 1)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hqC]; congr 1; omega
      have hz2 : (e ^ (2 : ℕ))⁻¹ * e ^ (-n) = Complex.exp (-Complex.I * ((n + 2 : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ he_ne]
        dsimp only [e]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
      rw [mul_inv, show ((q : ℂ)⁻¹ * (e ^ 2)⁻¹ * F e) * ((q : ℂ) ^ (-n) * e ^ (-n)) =
        ((q : ℂ)⁻¹ * (q : ℂ) ^ (-n)) * (F e * ((e ^ 2)⁻¹ * e ^ (-n))) by ring, hz1, hz2]
    rw [hl] at hr
    have hr' : a n = (q : ℂ) ^ (-(n + 1)) * a (n + 2) := by
      calc a n = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((q : ℂ) ^ (-(n + 1)) *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), F (Complex.exp (Complex.I * (θ : ℂ))) *
                Complex.exp (-Complex.I * ((n + 2 : ℤ) : ℂ) * (θ : ℂ))) := hr
        _ = (q : ℂ) ^ (-(n + 1)) * a (n + 2) := by dsimp only [a]; ring
    calc a (n + 2) = (q : ℂ) ^ (n + 1) * ((q : ℂ) ^ (-(n + 1)) * a (n + 2)) := by
          rw [← mul_assoc, ← zpow_add₀ hqC, show n + 1 + -(n + 1) = 0 by omega, zpow_zero, one_mul]
      _ = (q : ℂ) ^ (n + 1) * a n := by rw [← hr']
  -- Symmetry: a (-n) = a n
  have ha_symm : ∀ n : ℤ, a (-n) = a n := by
    intro n
    dsimp only [a]; congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ => F (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))
      (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hsub
    have hper : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        F (Complex.exp (Complex.I * (((2 * Real.pi - θ : ℝ) : ℂ)))) *
          Complex.exp (-Complex.I * (n : ℂ) * (((2 * Real.pi - θ : ℝ) : ℂ)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          F (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ)) := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have he1 : Complex.exp (Complex.I * (((2 * Real.pi - θ : ℝ) : ℂ))) =
          (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
        rw [show Complex.I * (((2 * Real.pi - θ : ℝ) : ℂ)) =
          (2 * Real.pi : ℂ) * Complex.I + -(Complex.I * (θ : ℂ)) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul, Complex.exp_neg]
      have he2 : Complex.exp (-Complex.I * (n : ℂ) * (((2 * Real.pi - θ : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [show -Complex.I * (n : ℂ) * (((2 * Real.pi - θ : ℝ) : ℂ)) =
          ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + -Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      rw [he1, he2, hF_inv]
    rw [hper] at hsub; exact hsub
  -- Exact closed forms: a (2k) = q^(k^2) * a 0 AND a (2k+1) = q^(k(k+1)) * a 1!
  have ha_even_nat : ∀ k : ℕ, a (2 * (k : ℤ)) = (q : ℂ) ^ (k ^ 2) * a 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hst := ha_step (2 * (k : ℤ))
      rw [show 2 * ((k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 2 by push_cast; ring, hst, ih, ← mul_assoc]
      congr 1; rw [show (2 * (k : ℤ) + 1) = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_add]
      congr 1; ring
  have ha_odd_nat : ∀ k : ℕ, a (2 * (k : ℤ) + 1) = (q : ℂ) ^ (k * (k + 1)) * a 1 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hst := ha_step (2 * (k : ℤ) + 1)
      rw [show 2 * ((k + 1 : ℕ) : ℤ) + 1 = (2 * (k : ℤ) + 1) + 2 by push_cast; ring, hst, ih, ← mul_assoc]
      congr 1; rw [show (2 * (k : ℤ) + 1 + 1) = ((2 * k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_add]
      congr 1; ring
  have ha_all : ∀ n : ℤ, ‖a n‖ ≤ (‖a 0‖ + ‖a 1‖) * q ^ (n.natAbs / 2) := by
    intro n
    have hbd_even : ∀ k : ℕ, ‖a (2 * (k : ℤ))‖ ≤ (‖a 0‖ + ‖a 1‖) * q ^ k := by
      intro k; rw [ha_even_nat, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have hle : q ^ (k ^ 2) ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
      calc q ^ (k ^ 2) * ‖a 0‖ ≤ q ^ k * (‖a 0‖ + ‖a 1‖) := by nlinarith [norm_nonneg (a 0), norm_nonneg (a 1), pow_nonneg hq0.le k]
        _ = _ := by ring
    have hbd_odd : ∀ k : ℕ, ‖a (2 * (k : ℤ) + 1)‖ ≤ (‖a 0‖ + ‖a 1‖) * q ^ k := by
      intro k; rw [ha_odd_nat, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have hle : q ^ (k * (k + 1)) ≤ q ^ k := pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
      calc q ^ (k * (k + 1)) * ‖a 1‖ ≤ q ^ k * (‖a 0‖ + ‖a 1‖) := by nlinarith [norm_nonneg (a 0), norm_nonneg (a 1), pow_nonneg hq0.le k]
        _ = _ := by ring
    have habs : a n = a (n.natAbs : ℤ) := by
      rcases le_or_gt 0 n with h | h
      · simp [Int.natAbs_of_nonneg h]
      · rw [← ha_symm n]; congr 1; omega
    rw [habs]
    rcases Nat.even_or_odd n.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show k + k = 2 * k by ring, show (2 * k) / 2 = k by omega]
      exact_mod_cast hbd_even k
    · rw [hk, show (2 * k + 1) / 2 = k by omega]
      exact_mod_cast hbd_odd k
  -- Even stronger bound for Fourier convergence on any circle |z| = r > 0!
  have ha_sq_bd : ∀ n : ℤ, ‖a n‖ ≤ (‖a 0‖ + ‖a 1‖) * q ^ ((n.natAbs / 2) ^ 2) := by
    intro n
    have habs : a n = a (n.natAbs : ℤ) := by
      rcases le_or_gt 0 n with h | h
      · simp [Int.natAbs_of_nonneg h]
      · rw [← ha_symm n]; congr 1; omega
    rw [habs]
    rcases Nat.even_or_odd n.natAbs with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show k + k = 2 * k by ring, show (2 * k) / 2 = k by omega]
      rw [show ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; rfl, ha_even_nat,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      nlinarith [norm_nonneg (a 0), norm_nonneg (a 1), pow_nonneg hq0.le (k ^ 2)]
    · rw [hk, show (2 * k + 1) / 2 = k by omega]
      rw [show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by push_cast; rfl, ha_odd_nat,
        norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      have hle : q ^ (k * (k + 1)) ≤ q ^ (k ^ 2) := pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
      nlinarith [norm_nonneg (a 0), norm_nonneg (a 1), pow_nonneg hq0.le (k ^ 2)]
  -- Expand θ ↦ F(r e^{iθ}) as a uniformly convergent Fourier series on AddCircle (2π)
  have hF_series : ∀ (r : ℝ), 0 < r → ∀ θ : ℝ,
      F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
        ∑' n : ℤ, a n * ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ n := by
    intro r hr θ
    have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    have hper : Function.Periodic (fun t : ℝ => F ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) (2 * Real.pi) := by
      intro t; dsimp only
      rw [show Complex.I * (((t + 2 * Real.pi : ℝ) : ℂ)) = Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hcont : Continuous (fun t : ℝ => F ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))) := by
      have hc_z : Continuous (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      exact continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := F) (f := fun u : ℝ => (r : ℂ) * Complex.exp (Complex.I * (u : ℂ)))
          (hF_diff.differentiableAt (isOpen_compl_singleton.mem_nhds
            (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)))).continuousAt
          hc_z.continuousAt
    let g : C(AddCircle (2 * Real.pi), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcont⟩
    have hfc : ∀ n : ℤ, fourierCoeff g n = a n * (r : ℂ) ^ n := by
      intro n
      rw [fourierCoeff_eq_intervalIntegral g n 0, zero_add]
      have h1 := ha_rad n r hr
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hint_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), @fourier (2 * Real.pi) (-n) x • g x) =
          (∫ x in (0 : ℝ)..(2 * Real.pi),
            F ((r : ℂ) * Complex.exp (Complex.I * (x : ℂ))) *
              ((r : ℂ) * Complex.exp (Complex.I * (x : ℂ))) ^ (-n)) * (r : ℂ) ^ n := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun x _ => ?_
        have hgf : g (x : AddCircle (2 * Real.pi)) = F ((r : ℂ) * Complex.exp (Complex.I * (x : ℂ))) := rfl
        rw [hgf, fourier_coe_apply, smul_eq_mul, mul_zpow]
        have hrc : (r : ℂ) ^ (-n) * (r : ℂ) ^ n = 1 := by
          rw [← zpow_add₀ hrC, neg_add_cancel, zpow_zero]
        have hec : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(2 * Real.pi)) =
            (Complex.exp (Complex.I * (x : ℂ))) ^ (-n) := by
          rw [← Complex.exp_int_mul]; congr 1
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          push_cast; field_simp [hpi]
        rw [hec]; linear_combination
          (F ((r : ℂ) * Complex.exp (Complex.I * (x : ℂ))) * (Complex.exp (Complex.I * (x : ℂ))) ^ (-n)) * hrc.symm
      rw [Complex.real_smul, one_div, hint_eq]; push_cast; rw [h1]; push_cast; ring
    have hsum_nat_r : ∀ R : ℝ, 0 < R → Summable (fun m : ℕ => q ^ ((m / 2) ^ 2) * R ^ m) := by
      intro R hR
      have hev : ∀ᶠ m : ℕ in atTop, q ^ ((m / 2) ^ 2) * R ^ m ≤ (1 / 2 : ℝ) ^ m := by
        have ht : Tendsto (fun m : ℕ => q ^ (m / 8) * R) atTop (𝓝 0) := by
          have ht1 : Tendsto (fun m : ℕ => m / 8) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b => ⟨8 * b, fun m hm => by omega⟩
          simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp ht1).mul_const R
        filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
        have hexp : (m / 8) * m ≤ (m / 2) ^ 2 := by
          set k := m / 8
          by_cases hk : k = 0
          · simp [hk]
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
            have h1 : m ≤ 8 * k + 7 := by omega
            have h2 : 4 * k ≤ m / 2 := by omega
            calc k * m ≤ k * (8 * k + 7) := Nat.mul_le_mul_left k h1
              _ ≤ 16 * k ^ 2 := by nlinarith only [hk1]
              _ = (4 * k) ^ 2 := by ring
              _ ≤ (m / 2) ^ 2 := Nat.pow_le_pow_left h2 2
        calc q ^ ((m / 2) ^ 2) * R ^ m
            ≤ q ^ ((m / 8) * m) * R ^ m :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0.le hq1.le hexp) (by positivity)
          _ = (q ^ (m / 8) * R) ^ m := by rw [mul_pow, ← pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hm.le m
      exact Summable.of_norm_bounded_eventually (g := fun m : ℕ => (1 / 2 : ℝ) ^ m)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        (Nat.cofinite_eq_atTop ▸ by
          filter_upwards [hev] with m hm; rwa [Real.norm_of_nonneg (by positivity)])
    have hsum_fc : Summable (fourierCoeff g) := by
      refine Summable.of_norm ?_
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          ((hsum_nat_r r hr).mul_left (‖a 0‖ + ‖a 1‖))
        rw [hfc, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le, zpow_natCast]
        have h := ha_sq_bd (m : ℤ); simp only [Int.natAbs_natCast] at h
        exact mul_le_mul_of_nonneg_right h (pow_nonneg hr.le m) |>.trans_eq (by ring)
      · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
          ((hsum_nat_r r⁻¹ (inv_pos.mpr hr)).mul_left (‖a 0‖ + ‖a 1‖))
        rw [hfc, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr.le, zpow_neg, zpow_natCast, ← inv_pow]
        have h := ha_sq_bd (-(m : ℤ)); simp only [Int.natAbs_neg, Int.natAbs_natCast] at h
        exact mul_le_mul_of_nonneg_right h (pow_nonneg (inv_nonneg.mpr hr.le) m) |>.trans_eq (by ring)
    have hhs : HasSum (fun n : ℤ => fourierCoeff g n • fourier n (θ : AddCircle (2 * Real.pi)))
        (g (θ : AddCircle (2 * Real.pi))) :=
      (ContinuousMap.evalCLM ℂ (θ : AddCircle (2 * Real.pi))).hasSum (hasSum_fourier_series_of_summable hsum_fc)
    rw [show g (θ : AddCircle (2 * Real.pi)) = F ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) from rfl] at hhs
    rw [← hhs.tsum_eq]
    congr 1; ext n
    rw [hfc, smul_eq_mul, fourier_coe_apply, mul_zpow]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show 2 * ↑Real.pi * Complex.I * ↑n * ↑θ / ↑(2 * Real.pi) = (n : ℂ) * (Complex.I * (θ : ℂ)) by
        push_cast; field_simp [hpi], Complex.exp_int_mul]
    ring
  -- Evaluate at r = 1, θ = 0 and r = 1, θ = π to force BOTH a 0 = 0 AND a 1 = 0!
  have hsum_q : Summable (fun n : ℤ => q ^ ((n.natAbs / 2) ^ 2)) := by
    have hnat : Summable (fun m : ℕ => q ^ ((m / 2) ^ 2)) := by
      have hev : ∀ᶠ m : ℕ in atTop, q ^ ((m / 2) ^ 2) ≤ (1 / 2 : ℝ) ^ m := by
        have ht : Tendsto (fun m : ℕ => q ^ (m / 8)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
            (Filter.tendsto_atTop_atTop.mpr fun b => ⟨8 * b, fun m hm => by omega⟩)
        filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm
        have hexp : (m / 8) * m ≤ (m / 2) ^ 2 := by
          set k := m / 8
          by_cases hk : k = 0
          · simp [hk]
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
            have h1 : m ≤ 8 * k + 7 := by omega
            have h2 : 4 * k ≤ m / 2 := by omega
            calc k * m ≤ k * (8 * k + 7) := Nat.mul_le_mul_left k h1
              _ ≤ 16 * k ^ 2 := by nlinarith only [hk1]
              _ = (4 * k) ^ 2 := by ring
              _ ≤ (m / 2) ^ 2 := Nat.pow_le_pow_left h2 2
        calc q ^ ((m / 2) ^ 2) ≤ q ^ ((m / 8) * m) := pow_le_pow_of_le_one hq0.le hq1.le hexp
          _ = (q ^ (m / 8)) ^ m := by rw [pow_mul]
          _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) hm.le m
      exact Summable.of_norm_bounded_eventually (g := fun m : ℕ => (1 / 2 : ℝ) ^ m)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        (Nat.cofinite_eq_atTop ▸ by
          filter_upwards [hev] with m hm; rwa [Real.norm_of_nonneg (by positivity)])
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · simpa only [Int.natAbs_natCast] using hnat
    · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hnat
  have hsum_norm : Summable (fun n : ℤ => ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ha_sq_bd (hsum_q.mul_left _)
  have ha_sum_even_pos : 0 < ∑' k : ℤ, q ^ (k ^ 2).toNat := by
    have hsm : Summable (fun k : ℤ => q ^ (k ^ 2).toNat) := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩ <;>
      · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
          (summable_geometric_of_lt_one hq0.le hq1)
        have h1 : (((k : ℤ) ^ 2).toNat) = k ^ 2 := by simp [sq]; omega
        have h2 : ((-(k : ℤ)) ^ 2).toNat = k ^ 2 := by simp [sq]; omega
        first | rw [h1] | rw [h2]
        exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
    exact lt_of_lt_of_le (show 0 < q ^ ((0 : ℤ) ^ 2).toNat by simp)
      (hsm.le_tsum (0 : ℤ) fun _ _ => by positivity)
  have ha_sum_odd_pos : 0 < ∑' k : ℤ, q ^ (k * (k + 1)).toNat := by
    have hsm : Summable (fun k : ℤ => q ^ (k * (k + 1)).toNat) := by
      refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
      · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
          (summable_geometric_of_lt_one hq0.le hq1)
        have h1 : ((k : ℤ) * ((k : ℤ) + 1)).toNat = k * (k + 1) := by
          exact_mod_cast Int.toNat_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1))
        rw [h1]; exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
      · refine (summable_nat_add_iff 1).mp ?_
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
          (summable_geometric_of_lt_one hq0.le hq1)
        have h2 : ((-(↑(m + 1) : ℤ)) * (-(↑(m + 1) : ℤ) + 1)).toNat = (m + 1) * m := by
          have : (-(↑(m + 1) : ℤ)) * (-(↑(m + 1) : ℤ) + 1) = (((m + 1) * m : ℕ) : ℤ) := by
            push_cast; ring
          rw [this, Int.toNat_natCast]
        rw [h2]; exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith : m ≤ (m + 1) * m)
    exact lt_of_lt_of_le (show 0 < q ^ ((0 : ℤ) * (0 + 1)).toNat by simp)
      (hsm.le_tsum (0 : ℤ) fun _ _ => by positivity)
  have hev_eq : ∀ k : ℤ, a (2 * k) = (q : ℂ) ^ (k ^ 2).toNat * a 0 := by
    intro k
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      have h1 : (((k : ℤ) ^ 2).toNat) = k ^ 2 := by simp [sq]; omega
      rw [h1]; exact ha_even_nat k
    · have hpos : 0 ≤ -k := by omega
      lift -k to ℕ using hpos with m hm
      have hk_eq : k = -(m : ℤ) := by omega
      subst hk_eq
      rw [show 2 * (-(m : ℤ)) = -(2 * (m : ℤ)) by ring, ha_symm,
        show ((-(m : ℤ)) ^ 2).toNat = m ^ 2 by simp [sq]; omega]
      exact ha_even_nat m
  have hod_eq : ∀ k : ℤ, a (2 * k + 1) = (q : ℂ) ^ (k * (k + 1)).toNat * a 1 := by
    intro k
    rcases le_or_gt 0 k with hk | hk
    · lift k to ℕ using hk
      have h1 : ((k : ℤ) * ((k : ℤ) + 1)).toNat = k * (k + 1) := by
        exact_mod_cast Int.toNat_of_nonneg (by positivity : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) + 1))
      rw [h1]; exact ha_odd_nat k
    · have hpos : 0 ≤ -(k + 1) := by omega
      lift -(k + 1) to ℕ using hpos with m hm
      have hk_eq : k = -(m : ℤ) - 1 := by omega
      subst hk_eq
      rw [show 2 * (-(m : ℤ) - 1) + 1 = -(2 * (m : ℤ) + 1) by ring, ha_symm,
        show ((-(m : ℤ) - 1) * (-(m : ℤ) - 1 + 1)).toNat = m * (m + 1) by
          have : (-(m : ℤ) - 1) * (-(m : ℤ) - 1 + 1) = ((m * (m + 1) : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]]
      exact ha_odd_nat m
  have hsum_a_even : Summable (fun k : ℤ => a (2 * k)) :=
    (Summable.of_norm hsum_norm).comp_injective (i := fun k : ℤ => 2 * k) fun i j h => by
      dsimp only at h; omega
  have hsum_a_odd : Summable (fun k : ℤ => a (2 * k + 1)) :=
    (Summable.of_norm hsum_norm).comp_injective (i := fun k : ℤ => 2 * k + 1) fun i j h => by
      dsimp only at h; omega
  have hsplit_sum : ∀ s : ℂ, (s = 1 ∨ s = -1) →
      (∑' n : ℤ, a n * s ^ n) = (∑' k : ℤ, a (2 * k)) + s * (∑' k : ℤ, a (2 * k + 1)) := by
    intro s hs
    have hev_p : ∀ k : ℤ, s ^ (2 * k) = 1 := fun k => by
      rw [zpow_mul]; rcases hs with rfl | rfl <;> simp
    have hod_p : ∀ k : ℤ, s ^ (2 * k + 1) = s := fun k => by
      rw [zpow_add₀ (by rcases hs with rfl | rfl <;> norm_num), hev_p, one_mul, zpow_one]
    have hse : HasSum (fun k : ℤ => a (2 * k) * s ^ (2 * k)) (∑' k : ℤ, a (2 * k)) := by
      simpa only [hev_p, mul_one] using hsum_a_even.hasSum
    have hso : HasSum (fun k : ℤ => a (2 * k + 1) * s ^ (2 * k + 1)) (s * ∑' k : ℤ, a (2 * k + 1)) := by
      simpa only [hod_p, mul_comm s] using (hsum_a_odd.hasSum.mul_left s)
    have hboth : HasSum (fun n : ℤ => a n * s ^ n)
        ((∑' k : ℤ, a (2 * k)) + s * ∑' k : ℤ, a (2 * k + 1)) := by
      rw [← Equiv.hasSum_iff (show ℤ ⊕ ℤ ≃ ℤ from
        { toFun := Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1)
          invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
          left_inv := fun x => by cases x with | inl k => simp | inr k => simp; omega
          right_inv := fun n => by dsimp; split_ifs with h <;> simp <;> omega })]
      exact hse.sum hso
    exact hboth.tsum_eq
  have hF1_eq : (∑' k : ℤ, a (2 * k)) + (∑' k : ℤ, a (2 * k + 1)) = 0 := by
    have h := hF_series 1 zero_lt_one 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hF_one] at h
    rw [hsplit_sum 1 (Or.inl rfl), one_mul] at h; exact h.symm
  have hFm1_eq : (∑' k : ℤ, a (2 * k)) - (∑' k : ℤ, a (2 * k + 1)) = 0 := by
    have h := hF_series 1 zero_lt_one Real.pi
    simp only [Complex.ofReal_one, one_mul, mul_comm Complex.I, Complex.exp_pi_mul_I, hF_neg_one] at h
    rw [hsplit_sum (-1) (Or.inr rfl)] at h; linear_combination -h
  have hE0 : ∑' k : ℤ, a (2 * k) = 0 := by linear_combination (hF1_eq + hFm1_eq) / 2
  have hO0 : ∑' k : ℤ, a (2 * k + 1) = 0 := by linear_combination (hF1_eq - hFm1_eq) / 2
  have ha0_zero : a 0 = 0 := by
    have h := hE0
    simp_rw [hev_eq, tsum_mul_right] at h
    have hc : (∑' k : ℤ, (q : ℂ) ^ (k ^ 2).toNat) = ((∑' k : ℤ, q ^ (k ^ 2).toNat : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; congr 1; ext k; push_cast; rfl
    rw [hc] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr ha_sum_even_pos.ne')
  have ha1_zero : a 1 = 0 := by
    have h := hO0
    simp_rw [hod_eq, tsum_mul_right] at h
    have hc : (∑' k : ℤ, (q : ℂ) ^ (k * (k + 1)).toNat) = ((∑' k : ℤ, q ^ (k * (k + 1)).toNat : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; congr 1; ext k; push_cast; rfl
    rw [hc] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr ha_sum_odd_pos.ne')
  have ha_zero : ∀ n : ℤ, a n = 0 := fun n => by
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring, hev_eq, ha0_zero, mul_zero]
    · rw [hod_eq, ha1_zero, mul_zero]
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpol : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
  rw [hpol, hF_series ‖z‖ hz_pos (Complex.arg z)]
  simp [ha_zero]

/-- Wikström 2026, Lemma 4.2, eq. (16): for `x > 0` and `‖u‖ = 1`,
`E(-1)² ‖E(x u)‖² = E(-x)² ‖E(u)‖² + E(x)² ‖E(-u)‖²`. -/
theorem theta_id_1 {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖thetaE q (-1)‖ ^ 2 * ‖thetaE q ((x : ℂ) * u)‖ ^ 2 =
      ‖thetaE q (-(x : ℂ))‖ ^ 2 * ‖thetaE q u‖ ^ 2 +
      ‖thetaE q (x : ℂ)‖ ^ 2 * ‖thetaE q (-u)‖ ^ 2 := by
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hu_inv : u⁻¹ = conj u := by
    have hmul : u * conj u = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hsq : ∀ w : ℂ, thetaE q w * conj (thetaE q w) = ((‖thetaE q w‖ ^ 2 : ℝ) : ℂ) := fun w => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hid := theta_id_quad hq0 hq1 hxC hu_ne
  rw [show (x : ℂ) / u = conj ((x : ℂ) * u) by rw [div_eq_mul_inv, hu_inv, map_mul, Complex.conj_ofReal],
    show u⁻¹ = conj u from hu_inv,
    show (-u)⁻¹ = conj (-u) by rw [inv_neg, hu_inv, map_neg],
    thetaE_conj hq0.le hq1, thetaE_conj hq0.le hq1, thetaE_conj hq0.le hq1] at hid
  obtain ⟨hE1_pos, hE1_eq⟩ := thetaE_neg_one_pos hq0 hq1
  obtain ⟨hEx_pos, hEx_eq⟩ := thetaE_neg_real_pos hq0 hq1 hx
  have hEr : thetaE q (x : ℂ) = ((thetaE q (x : ℂ)).re : ℂ) := by
    have h := thetaE_conj hq0.le hq1 (x : ℂ); rw [Complex.conj_ofReal] at h
    exact Complex.ext rfl (by have := congrArg Complex.im h; simp only [Complex.conj_im] at this; simp only [Complex.ofReal_im]; linarith)
  have h1 : thetaE q (-1) ^ 2 = ((‖thetaE q (-1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hE1_eq, Complex.norm_real, Real.norm_of_nonneg hE1_pos.le]; push_cast; rfl
  have h2 : thetaE q (-(x : ℂ)) ^ 2 = ((‖thetaE q (-(x : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    rw [hEx_eq, Complex.norm_real, Real.norm_of_nonneg hEx_pos.le]; push_cast; rfl
  have h3 : thetaE q (x : ℂ) ^ 2 = ((‖thetaE q (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hEr, Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  rw [mul_assoc, hsq, mul_assoc, hsq, mul_assoc, hsq, h1, h2, h3] at hid
  exact_mod_cast hid

/-- Wikström 2026, Lemma 4.2, eq. (17): for `0 < c < 1`, `q = c²`, `x > 0`,
`E(-1)² (q / x) E(-x / c)² = E(-c)² E(-x)² - E(c)² E(x)²`. -/
theorem theta_id_2 {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hx : 0 < x) :
    ‖thetaE (c ^ 2) (-1)‖ ^ 2 * (c ^ 2 / x) * ‖thetaE (c ^ 2) (-((x / c : ℝ) : ℂ))‖ ^ 2 =
      ‖thetaE (c ^ 2) (-(c : ℂ))‖ ^ 2 * ‖thetaE (c ^ 2) (-(x : ℂ))‖ ^ 2 -
      ‖thetaE (c ^ 2) (c : ℂ)‖ ^ 2 * ‖thetaE (c ^ 2) (x : ℂ)‖ ^ 2 := by
  set q : ℝ := c ^ 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0.ne'
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hid := theta_id_quad hq0 hq1 hcC (neg_ne_zero.mpr hxC)
  -- Simplify each factor:
  have hL1 : thetaE q ((c : ℂ) * -(x : ℂ)) = ((c / x : ℝ) : ℂ) * thetaE q (-((x / c : ℝ) : ℂ)) := by
    rw [show (c : ℂ) * -(x : ℂ) = (q : ℂ) * (-((x / c : ℝ) : ℂ)) by dsimp only [q]; push_cast; field_simp [hcC],
      thetaE_mul_q hq0 hq1 (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by positivity)))]
    push_cast; field_simp [hcC, hxC]
  have hL2 : thetaE q ((c : ℂ) / -(x : ℂ)) = ((c / x : ℝ) : ℂ) * thetaE q (-((x / c : ℝ) : ℂ)) := by
    rw [show (c : ℂ) / -(x : ℂ) = (q : ℂ) / ((c : ℂ) * -(x : ℂ)) by dsimp only [q]; push_cast; field_simp [hcC, hxC],
      thetaE_q_div hq0 hq1 (mul_ne_zero hcC (neg_ne_zero.mpr hxC)), hL1]
  have hR1 : thetaE q (-(x : ℂ)) * thetaE q (-(x : ℂ))⁻¹ = (x : ℂ)⁻¹ * thetaE q (-(x : ℂ)) ^ 2 := by
    rw [thetaE_inv (neg_ne_zero.mpr hxC)]; field_simp [hxC]
  have hR2 : thetaE q (-(-(x : ℂ))) * thetaE q (-(-(x : ℂ)))⁻¹ = -(x : ℂ)⁻¹ * thetaE q (x : ℂ) ^ 2 := by
    rw [neg_neg, thetaE_inv hxC]; field_simp [hxC]
  rw [hL1, hL2, mul_assoc _ (thetaE q (-(x : ℂ))), hR1,
    mul_assoc _ (thetaE q (-(-(x : ℂ)))), hR2] at hid
  -- Multiply by x and take real parts (all factors are real).
  have hreal_sq : ∀ (r : ℝ), thetaE q (r : ℂ) ^ 2 = ((‖thetaE q (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro r
    have hconj : conj (thetaE q (r : ℂ)) = thetaE q (r : ℂ) := by
      rw [← thetaE_conj hq0.le hq1, Complex.conj_ofReal]
    have h1 : thetaE q (r : ℂ) = ((thetaE q (r : ℂ)).re : ℂ) :=
      Complex.ext rfl (by
        have := congrArg Complex.im hconj
        simp only [Complex.conj_im] at this
        simp only [Complex.ofReal_im]; linarith)
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  have hmul_x : (x : ℂ) * (thetaE q (-1) ^ 2 *
      (((c / x : ℝ) : ℂ) * thetaE q (-((x / c : ℝ) : ℂ))) *
      (((c / x : ℝ) : ℂ) * thetaE q (-((x / c : ℝ) : ℂ)))) =
      (x : ℂ) * (thetaE q (-(c : ℂ)) ^ 2 * ((x : ℂ)⁻¹ * thetaE q (-(x : ℂ)) ^ 2) +
        thetaE q (c : ℂ) ^ 2 * (-(x : ℂ)⁻¹ * thetaE q (x : ℂ) ^ 2)) := by
    rw [hid]
  have hL_eq : (x : ℂ) * (thetaE q (-1) ^ 2 *
      (((c / x : ℝ) : ℂ) * thetaE q (-((x / c : ℝ) : ℂ))) *
      (((c / x : ℝ) : ℂ) * thetaE q (-((x / c : ℝ) : ℂ)))) =
      ((‖thetaE q (-1)‖ ^ 2 * (c ^ 2 / x) * ‖thetaE q (-((x / c : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
    rw [show thetaE q (-1) = thetaE q ((-1 : ℝ) : ℂ) by norm_cast,
      show thetaE q (-((x / c : ℝ) : ℂ)) = thetaE q ((-(x / c) : ℝ) : ℂ) by push_cast; rfl]
    calc (x : ℂ) * (thetaE q ((-1 : ℝ) : ℂ) ^ 2 *
            (((c / x : ℝ) : ℂ) * thetaE q ((-(x / c) : ℝ) : ℂ)) *
            (((c / x : ℝ) : ℂ) * thetaE q ((-(x / c) : ℝ) : ℂ)))
        = thetaE q ((-1 : ℝ) : ℂ) ^ 2 * ((c ^ 2 / x : ℝ) : ℂ) * thetaE q ((-(x / c) : ℝ) : ℂ) ^ 2 := by
          push_cast; field_simp [hxC]
      _ = _ := by rw [hreal_sq (-1), hreal_sq (-(x / c))]; push_cast; rfl
  have hR_eq : (x : ℂ) * (thetaE q (-(c : ℂ)) ^ 2 * ((x : ℂ)⁻¹ * thetaE q (-(x : ℂ)) ^ 2) +
        thetaE q (c : ℂ) ^ 2 * (-(x : ℂ)⁻¹ * thetaE q (x : ℂ) ^ 2)) =
      ((‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(x : ℂ))‖ ^ 2 -
        ‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [show thetaE q (-(c : ℂ)) = thetaE q ((-c : ℝ) : ℂ) by push_cast; rfl,
      show thetaE q (-(x : ℂ)) = thetaE q ((-x : ℝ) : ℂ) by push_cast; rfl]
    calc (x : ℂ) * (thetaE q ((-c : ℝ) : ℂ) ^ 2 * ((x : ℂ)⁻¹ * thetaE q ((-x : ℝ) : ℂ) ^ 2) +
            thetaE q (c : ℂ) ^ 2 * (-(x : ℂ)⁻¹ * thetaE q (x : ℂ) ^ 2))
        = thetaE q ((-c : ℝ) : ℂ) ^ 2 * thetaE q ((-x : ℝ) : ℂ) ^ 2 -
          thetaE q (c : ℂ) ^ 2 * thetaE q (x : ℂ) ^ 2 := by field_simp [hxC]; ring
      _ = _ := by rw [hreal_sq (-c), hreal_sq (-x), hreal_sq c, hreal_sq x]; push_cast; rfl
  rw [hL_eq, hR_eq] at hmul_x
  exact_mod_cast hmul_x

/-! ### 4. Chord Inequality, Sharp Circle Estimate `betaTheta`, and Lemma 6.1 -/

/-- Exact contraction factor `σ(t) = κ * (1 - t)/(1 + t) * Φ(qt) * Φ(q/t)` where `κ = Φ(c)²`. -/
noncomputable def sigmaTheta (c t : ℝ) : ℝ :=
  phiInf (c ^ 2) c ^ 2 * ((1 - t) / (1 + t)) *
    phiInf (c ^ 2) (c ^ 2 * t) * phiInf (c ^ 2) (c ^ 2 / t)

/-- Sharp circle-estimate factor `β_c(t) = (1 - σ(t)) / (1 + σ(t))` (Wikström 2026, eq. (26)). -/
noncomputable def betaTheta (c t : ℝ) : ℝ :=
  (1 - sigmaTheta c t) / (1 + sigmaTheta c t)

lemma sigmaTheta_pos {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht_lo : c ^ 2 < t) (ht_hi : t < 1) :
    0 < sigmaTheta c t := by
  set q := c ^ 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have hκ : 0 < phiInf q c := phiInf_pos hq0.le hq1 hc0.le hc1
  have hqt_lt1 : q * t < 1 := by dsimp only [q]; nlinarith
  have hqdt_lt1 : q / t < 1 := (div_lt_one (hq0.trans ht_lo)).mpr ht_lo
  have hp1 : 0 < phiInf q (q * t) := phiInf_pos hq0.le hq1 (mul_nonneg hq0.le (hq0.trans ht_lo).le) hqt_lt1
  have hp2 : 0 < phiInf q (q / t) := phiInf_pos hq0.le hq1 (div_nonneg hq0.le (hq0.trans ht_lo).le) hqdt_lt1
  have hrat : 0 < (1 - t) / (1 + t) := div_pos (by linarith) (by linarith [hq0.trans ht_lo])
  unfold sigmaTheta; exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hκ) hrat) hp1) hp2

lemma betaTheta_pos_and_le_one {c t : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ht_lo : c ^ 2 < t) (ht_hi : t < 1) :
    0 ≤ betaTheta c t ∧ betaTheta c t ≤ 1 := by
  have hs := sigmaTheta_pos hc0 hc1 ht_lo ht_hi
  unfold betaTheta
  constructor
  · have hq0 : 0 ≤ c ^ 2 := sq_nonneg c
    have hq1 : c ^ 2 < 1 := by nlinarith
    have ht0 : 0 < t := (sq_pos_of_pos hc0).trans ht_lo
    have hphi_le : ∀ x : ℝ, 0 ≤ x → x < 1 → phiInf (c ^ 2) x ≤ 1 := fun x hx0 hx1 => by
      have h := (phiInf_enclosure hq0 hq1 hx0 hx1 0).2
      simpa using h
    have hσ_le : sigmaTheta c t ≤ 1 := by
      unfold sigmaTheta
      have h1 := hphi_le c hc0.le hc1
      have h2 := hphi_le (c ^ 2 * t) (mul_nonneg hq0 ht0.le) (by nlinarith)
      have h3 := hphi_le (c ^ 2 / t) (div_nonneg hq0 ht0.le) ((div_lt_one ht0).mpr ht_lo)
      have hκ0 : 0 ≤ phiInf (c ^ 2) c := (phiInf_pos hq0 hq1 hc0.le hc1).le
      have hp10 : 0 ≤ phiInf (c ^ 2) (c ^ 2 * t) := (phiInf_pos hq0 hq1 (mul_nonneg hq0 ht0.le) (by nlinarith)).le
      have hp20 : 0 ≤ phiInf (c ^ 2) (c ^ 2 / t) := (phiInf_pos hq0 hq1 (div_nonneg hq0 ht0.le) ((div_lt_one ht0).mpr ht_lo)).le
      have hrat : (1 - t) / (1 + t) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      have hrat0 : 0 ≤ (1 - t) / (1 + t) := div_nonneg (by linarith) (by linarith)
      calc phiInf (c ^ 2) c ^ 2 * ((1 - t) / (1 + t)) * phiInf (c ^ 2) (c ^ 2 * t) * phiInf (c ^ 2) (c ^ 2 / t)
          ≤ 1 ^ 2 * 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    exact div_nonneg (by linarith) (by linarith)
  · exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Exact relation `κ = E(c) / E(-c)` (Wikström 2026, eq. (14)). -/
lemma kappa_eq_thetaE_ratio {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    phiInf (c ^ 2) c ^ 2 = ‖thetaE (c ^ 2) (c : ℂ)‖ / ‖thetaE (c ^ 2) (-(c : ℂ))‖ := by
  have hq0 : 0 < c ^ 2 := by positivity
  have hq1 : c ^ 2 < 1 := by nlinarith
  have ht_lo : c ^ 2 < c := by nlinarith
  have h := thetaE_real_ratio hq0 hq1 ht_lo hc1
  have hprod : (1 - c) / (1 + c) * phiInf (c ^ 2) (c ^ 2 * c) * phiInf (c ^ 2) (c ^ 2 / c) =
      phiInf (c ^ 2) c ^ 2 := by
    rw [show c ^ 2 / c = c by field_simp [hc0.ne']]
    have hshift : (1 - c) / (1 + c) * phiInf (c ^ 2) (c ^ 2 * c) = phiInf (c ^ 2) c := by
      have hlim := phiInf_tendsto_partial hq0.le hq1 hc0.le
      have hlim1 : Tendsto (fun N : ℕ =>
          ∏ n ∈ Finset.range (N + 1), (1 - c * (c ^ 2) ^ n) / (1 + c * (c ^ 2) ^ n))
          atTop (𝓝 (phiInf (c ^ 2) c)) := hlim.comp (tendsto_add_atTop_nat 1)
      have hlim2 : Tendsto (fun N : ℕ =>
          (1 - c) / (1 + c) * ∏ n ∈ Finset.range N, (1 - (c ^ 2 * c) * (c ^ 2) ^ n) / (1 + (c ^ 2 * c) * (c ^ 2) ^ n))
          atTop (𝓝 ((1 - c) / (1 + c) * phiInf (c ^ 2) (c ^ 2 * c))) :=
        (phiInf_tendsto_partial hq0.le hq1 (by positivity)).const_mul _
      refine tendsto_nhds_unique hlim2 (hlim1.congr fun N => ?_)
      rw [Finset.prod_range_succ']
      simp only [pow_zero, mul_one]
      rw [mul_comm]; congr 1
      refine Finset.prod_congr rfl fun n _ => by ring
    rw [hshift]; ring
  rw [hprod] at h
  have hnorm := congrArg norm h
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hnorm
  exact hnorm.symm

/-- Key chord factor inequality (Wikström 2026, Lemma 4.4):
for `0 < c < 1`, `q = c²`, `u = exp(i α)`, `α ∈ ℝ`,
`κ * ‖E(u)‖² ≤ sin²(α/2) * (κ² * ‖E(u)‖² + ‖E(-u)‖²)` — wait, exact form:
`κ² * ‖E(u)‖² * (1 - sin²(α/2)) ≤ sin²(α/2) * ‖E(-u)‖²`! -/
lemma theta_chord_factor {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (α : ℝ) :
    phiInf (c ^ 2) c ^ 4 * ‖thetaE (c ^ 2) (Complex.exp (Complex.I * (α : ℂ)))‖ ^ 2 *
        (1 - Real.sin (α / 2) ^ 2) ≤
      Real.sin (α / 2) ^ 2 * ‖thetaE (c ^ 2) (-Complex.exp (Complex.I * (α : ℂ)))‖ ^ 2 := by
  set q : ℝ := c ^ 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  set u : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hu_inv : u⁻¹ = conj u := by
    dsimp only [u]; rw [← Complex.exp_neg, ← Complex.exp_conj]; congr 1; simp
  have hsin_id : ‖1 - u‖ ^ 2 = 4 * Real.sin (α / 2) ^ 2 := by
    dsimp only [u]
    rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    have hcos := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring, Real.cos_sq'] at hcos
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hcos_id : ‖1 + u‖ ^ 2 = 4 * Real.cos (α / 2) ^ 2 := by
    dsimp only [u]
    rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add]
    have hcos := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hEu_norm : ‖thetaE q u‖ ^ 2 = 4 * Real.sin (α / 2) ^ 2 * ‖thetaP q u‖ ^ 4 := by
    unfold thetaE
    rw [hu_inv, thetaP_conj hq0.le hq1 u, norm_mul, norm_mul, RCLike.norm_conj, mul_pow, mul_pow, hsin_id]
    ring
  have hEnu_norm : ‖thetaE q (-u)‖ ^ 2 = 4 * Real.cos (α / 2) ^ 2 * ‖thetaP q (-u)‖ ^ 4 := by
    unfold thetaE
    rw [show (-u)⁻¹ = -conj u by rw [inv_neg, hu_inv],
      show -conj u = conj (-u) by simp, thetaP_conj hq0.le hq1 (-u),
      norm_mul, norm_mul, RCLike.norm_conj, sub_neg_eq_add, mul_pow, mul_pow, hcos_id]
    ring
  have h1_sin : 1 - Real.sin (α / 2) ^ 2 = Real.cos (α / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  rw [hEu_norm, hEnu_norm, h1_sin]
  -- Reduce to: κ² * ‖thetaP q u‖⁴ ≤ ‖thetaP q (-u)‖⁴, i.e., κ ≤ ∏_{n≥1} ‖1 + q^n u‖² / ‖1 - q^n u‖²!
  suffices hP_bd : phiInf q c ^ 2 * ‖thetaP q u‖ ^ 2 ≤ ‖thetaP q (-u)‖ ^ 2 by
    have hsq : phiInf q c ^ 4 * ‖thetaP q u‖ ^ 4 ≤ ‖thetaP q (-u)‖ ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity) hP_bd 2
      linear_combination h
    calc Real.sin (α / 2) ^ 2 * (4 * Real.cos (α / 2) ^ 2 * ‖thetaP q (-u)‖ ^ 4)
        = 4 * Real.sin (α / 2) ^ 2 * Real.cos (α / 2) ^ 2 * ‖thetaP q (-u)‖ ^ 4 := by ring
      _ ≥ 4 * Real.sin (α / 2) ^ 2 * Real.cos (α / 2) ^ 2 * (phiInf q c ^ 4 * ‖thetaP q u‖ ^ 4) := by
          gcongr
      _ = phiInf q c ^ 4 * (4 * Real.sin (α / 2) ^ 2 * ‖thetaP q u‖ ^ 4) * Real.cos (α / 2) ^ 2 := by ring
  -- Compare partial products factor by factor:
  -- ((1 - c q^n)/(1 + c q^n))^2 ≤ ((1 - q^(n+1))/(1 + q^(n+1)))^2 ≤ |1 + q^(n+1) u|^2 / |1 - q^(n+1) u|^2!
  have hfac_bd : ∀ n : ℕ,
      ((1 - c * q ^ n) / (1 + c * q ^ n)) ^ 2 * ‖1 - (q : ℂ) ^ (n + 1) * u‖ ^ 2 ≤
        ‖1 - (q : ℂ) ^ (n + 1) * (-u)‖ ^ 2 := by
    intro n
    set r : ℝ := q ^ (n + 1)
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)
    have hcr_gt : r < c * q ^ n := by
      dsimp only [r, q]; rw [pow_succ']
      have hc2 : c ^ 2 < c := by nlinarith
      exact mul_lt_mul_of_pos_right hc2 (by positivity)
    have hmono : (1 - c * q ^ n) / (1 + c * q ^ n) ≤ (1 - r) / (1 + r) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hnn1 : 0 ≤ (1 - c * q ^ n) / (1 + c * q ^ n) :=
      div_nonneg (by
        have : c * q ^ n < 1 := by nlinarith [pow_le_one₀ hq0.le hq1.le (n := n)]
        linarith) (by positivity)
    have hstep1 : ((1 - c * q ^ n) / (1 + c * q ^ n)) ^ 2 ≤ ((1 - r) / (1 + r)) ^ 2 :=
      pow_le_pow_left₀ hnn1 hmono 2
    have hn_sub : ‖1 - (q : ℂ) ^ (n + 1) * u‖ ^ 2 = 1 - 2 * r * Real.cos α + r ^ 2 := by
      dsimp only [u, r]
      rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hrc : ((q : ℂ) ^ (n + 1)) = ((q ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hrc]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq α]
    have hn_add : ‖1 - (q : ℂ) ^ (n + 1) * (-u)‖ ^ 2 = 1 + 2 * r * Real.cos α + r ^ 2 := by
      dsimp only [u, r]
      rw [show (1 : ℂ) - (q : ℂ) ^ (n + 1) * -Complex.exp (Complex.I * (α : ℂ)) =
        1 + (q : ℂ) ^ (n + 1) * Complex.exp (Complex.I * (α : ℂ)) by ring,
        show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hrc : ((q : ℂ) ^ (n + 1)) = ((q ^ (n + 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hrc]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
      nlinarith [Real.sin_sq_add_cos_sq α]
    have hstep2 : ((1 - r) / (1 + r)) ^ 2 * (1 - 2 * r * Real.cos α + r ^ 2) ≤
        1 + 2 * r * Real.cos α + r ^ 2 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hdiff : (1 + 2 * r * Real.cos α + r ^ 2) * (1 + r) ^ 2 -
          (1 - r) ^ 2 * (1 - 2 * r * Real.cos α + r ^ 2) =
          4 * r * (1 + r ^ 2) * (1 + Real.cos α) := by ring
      have hnn : 0 ≤ 4 * r * (1 + r ^ 2) * (1 + Real.cos α) := by
        have hcos := Real.neg_one_le_cos α
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith [sq_nonneg r])) (by linarith)
      linarith
    rw [hn_sub, hn_add]
    exact (mul_le_mul_of_nonneg_right hstep1 (by rw [← hn_sub]; exact sq_nonneg _)).trans hstep2
  have hpart : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, (1 - c * q ^ n) / (1 + c * q ^ n)) ^ 2 *
        ‖∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * u)‖ ^ 2 ≤
        ‖∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * (-u))‖ ^ 2 := by
    intro N
    rw [← Finset.prod_pow, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib,
      norm_prod, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun n _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun n _ => hfac_bd n
  have hlimL := ((phiInf_tendsto_partial hq0.le hq1 hc0.le).pow 2).mul
    (((thetaP_tendsto_partial hq0.le hq1 u).norm).pow 2)
  have hlimR := ((thetaP_tendsto_partial hq0.le hq1 (-u)).norm).pow 2
  exact le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall hpart)

/-- Sharp circle estimate with `betaTheta` (Wikström 2026, Proposition 4.6 & eq. (25)):
for `f, g` holomorphic on `unitDisk` with `‖f‖ ≤ ‖g‖` on `annulus c`, and `c < ρ < 1`,
`∑' k, (‖a_k‖² - ‖b_k‖²)₊ ρ^{2k} ≤ betaTheta c (ρ²) * ∑' k, (‖b_k‖² - ‖a_k‖²)₊ ρ^{2k}`. -/
private lemma chord_M_bound {c ρ t σ α : ℝ} (hc0 : 0 < c) (hcr : c < ρ) (hr1 : ρ < 1)
    (ht_eq : t = ρ ^ 2) (hσ_pos : 0 < σ) (hσ_lt1 : σ < 1)
    (hσ_eq : σ = phiInf (c ^ 2) c ^ 2 * (‖thetaE (c ^ 2) (t : ℂ)‖ / ‖thetaE (c ^ 2) (-(t : ℂ))‖)) :
    let q := c ^ 2
    let u := Complex.exp (Complex.I * (α : ℂ))
    let M := (c / ρ) * (‖thetaE q (-((t / c : ℝ) : ℂ))‖ / ‖thetaE q (-(c : ℂ))‖) *
      (‖thetaE q u‖ / ‖thetaE q ((t : ℂ) * u)‖)
    let S := Real.sqrt (1 - σ ^ 2) / σ
    M ^ 2 * (1 + S ^ 2 * Real.sin (α / 2) ^ 2) ≤ S ^ 2 * Real.sin (α / 2) ^ 2 := by
  intro q u M S
  have hq0 : 0 < q := by dsimp only [q]; positivity
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have ht_lo : q < t := by rw [ht_eq]; dsimp only [q]; nlinarith
  have ht_hi : t < 1 := by rw [ht_eq]; nlinarith
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hEc_ne : ‖thetaE q (-(c : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (thetaE_ne_zero_of_neg_real hq0 hq1 hc0)
  have hEt_ne : ‖thetaE q (t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1
    (by rw [Complex.norm_real, Real.norm_of_nonneg (hq0.trans ht_lo).le]; exact ht_lo)
    (by rw [Complex.norm_real, Real.norm_of_nonneg (hq0.trans ht_lo).le]; exact ht_hi))
  have hEnt_ne : ‖thetaE q (-(t : ℂ))‖ ≠ 0 := norm_ne_zero_iff.mpr (thetaE_ne_zero_of_neg_real hq0 hq1 (hq0.trans ht_lo))
  have hEtu_ne : ‖thetaE q ((t : ℂ) * u)‖ ≠ 0 := norm_ne_zero_iff.mpr (thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1
    (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0.trans ht_lo).le, hu, mul_one]; exact ht_lo)
    (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0.trans ht_lo).le, hu, mul_one]; exact ht_hi))
  have hS2_eq : S ^ 2 = (1 - σ ^ 2) / σ ^ 2 := by dsimp only [S]; rw [div_pow, Real.sq_sqrt (by nlinarith)]
  have hid1 := theta_id_1 hq0 hq1 (hq0.trans ht_lo) hu
  have hid2 := theta_id_2 hc0 (hcr.trans hr1) (hq0.trans ht_lo)
  have hkap := kappa_eq_thetaE_ratio hc0 (hcr.trans hr1)
  have hch := theta_chord_factor hc0 (hcr.trans hr1) α
  have hσ2_eq : σ ^ 2 = (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2) /
      (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2) := by
    rw [hσ_eq, mul_pow, div_pow]
    change (phiInf q c ^ 2) ^ 2 * (‖thetaE q (t : ℂ)‖ ^ 2 / ‖thetaE q (-(t : ℂ))‖ ^ 2) = _
    dsimp only [q]; rw [hkap, div_pow]; ring
  have h1mσ2_eq : 1 - σ ^ 2 =
      (‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2) /
      (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2) := by
    rw [hσ2_eq, one_sub_div (by positivity), ← hid2]
  have hM2_eq : M ^ 2 = (q / t) * (‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 / ‖thetaE q (-(c : ℂ))‖ ^ 2) *
      (‖thetaE q u‖ ^ 2 / ‖thetaE q ((t : ℂ) * u)‖ ^ 2) := by
    dsimp only [M]; rw [mul_pow, mul_pow, div_pow, div_pow, div_pow]
    rw [show c ^ 2 / ρ ^ 2 = q / t by rw [ht_eq]]
  rw [hM2_eq, hS2_eq, h1mσ2_eq, hσ2_eq]
  have hden1 : 0 < ‖thetaE q (-(c : ℂ))‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hEc_ne.symm)
  have hden2 : 0 < ‖thetaE q (t : ℂ)‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hEt_ne.symm)
  have hden3 : 0 < ‖thetaE q (-(t : ℂ))‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hEnt_ne.symm)
  have hden4 : 0 < ‖thetaE q ((t : ℂ) * u)‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hEtu_ne.symm)
  have hden5 : 0 < ‖thetaE q (c : ℂ)‖ ^ 2 := by
    have hne : thetaE q (c : ℂ) ≠ 0 := thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1
      (by rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]; change c ^ 2 < c; nlinarith only [hc0, hcr, hr1])
      (by rw [Complex.norm_real, Real.norm_of_nonneg hc0.le]; exact hcr.trans hr1)
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsin2_eq : ‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q u‖ ^ 2 * (1 - Real.sin (α / 2) ^ 2) ≤
      Real.sin (α / 2) ^ 2 * ‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-u)‖ ^ 2 := by
    have hch' : (phiInf q c ^ 2) ^ 2 * ‖thetaE q u‖ ^ 2 * (1 - Real.sin (α / 2) ^ 2) ≤
        Real.sin (α / 2) ^ 2 * ‖thetaE q (-u)‖ ^ 2 := by
      simpa only [← pow_mul] using hch
    rw [hkap, div_pow] at hch'
    have hmul_c := mul_le_mul_of_nonneg_right hch' hden1.le
    have hden1' : ‖thetaE (c ^ 2) (-(c : ℂ))‖ ^ 2 ≠ 0 := hden1.ne'
    have hL_simp : ‖thetaE (c ^ 2) (c : ℂ)‖ ^ 2 / ‖thetaE (c ^ 2) (-(c : ℂ))‖ ^ 2 * ‖thetaE q u‖ ^ 2 *
        (1 - Real.sin (α / 2) ^ 2) * ‖thetaE (c ^ 2) (-(c : ℂ))‖ ^ 2 =
        ‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q u‖ ^ 2 * (1 - Real.sin (α / 2) ^ 2) := by
      dsimp only [q]; field_simp [hden1', show ‖thetaE (c ^ 2) (-(c : ℂ))‖ ≠ 0 from hEc_ne]
    rw [hL_simp] at hmul_c
    change ‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q u‖ ^ 2 * (1 - Real.sin (α / 2) ^ 2) ≤
      Real.sin (α / 2) ^ 2 * ‖thetaE q (-u)‖ ^ 2 * ‖thetaE q (-(c : ℂ))‖ ^ 2 at hmul_c
    linarith
  have hgoal : (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * ‖thetaE q u‖ ^ 2 *
      (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 +
        ‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * Real.sin (α / 2) ^ 2) ≤
      ‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 *
        Real.sin (α / 2) ^ 2 * ‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q ((t : ℂ) * u)‖ ^ 2 := by
    have ht_pos : 0 < t := hq0.trans ht_lo
    have hf_pos : 0 ≤ (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsin2_eq hf_pos
    have hsum_eq : ‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 +
        ‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 =
        ‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2 := by linarith [hid2]
    calc (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * ‖thetaE q u‖ ^ 2 *
          (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 +
            ‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * Real.sin (α / 2) ^ 2)
        = (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 *
            (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q u‖ ^ 2 * (1 - Real.sin (α / 2) ^ 2)) +
          (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * Real.sin (α / 2) ^ 2 *
            (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 +
              ‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2) *
            ‖thetaE q u‖ ^ 2 := by ring
      _ ≤ (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 *
            (Real.sin (α / 2) ^ 2 * ‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-u)‖ ^ 2) +
          (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * Real.sin (α / 2) ^ 2 *
            (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2) *
            ‖thetaE q u‖ ^ 2 := by rw [hsum_eq]; linarith
      _ = (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * Real.sin (α / 2) ^ 2 *
            ‖thetaE q (-(c : ℂ))‖ ^ 2 *
            (‖thetaE q (-(t : ℂ))‖ ^ 2 * ‖thetaE q u‖ ^ 2 +
              ‖thetaE q (t : ℂ)‖ ^ 2 * ‖thetaE q (-u)‖ ^ 2) := by ring
      _ = _ := by rw [← hid1]; ring
  have ht_pos : 0 < t := hq0.trans ht_lo
  have hLHS_eq : (q / t) * (‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 / ‖thetaE q (-(c : ℂ))‖ ^ 2) *
        (‖thetaE q u‖ ^ 2 / ‖thetaE q ((t : ℂ) * u)‖ ^ 2) *
        (1 + (‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 /
            (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2)) /
          (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 /
            (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2)) * Real.sin (α / 2) ^ 2) =
      ((q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * ‖thetaE q u‖ ^ 2 *
        (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 +
          ‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * Real.sin (α / 2) ^ 2)) /
        (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q ((t : ℂ) * u)‖ ^ 2 * ‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2) := by
    field_simp [hden1.ne', hden2.ne', hden3.ne', hden4.ne', hden5.ne', ht_pos.ne',
      hEc_ne, hEt_ne, hEnt_ne, hEtu_ne, show ‖thetaE q (c : ℂ)‖ ≠ 0 by
        intro h0; exact hden5.ne' (by rw [h0, zero_pow two_ne_zero])]
  have hRHS_eq : (‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 /
          (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2)) /
        (‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2 /
          (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q (-(t : ℂ))‖ ^ 2)) * Real.sin (α / 2) ^ 2 =
      (‖thetaE q (-1)‖ ^ 2 * (q / t) * ‖thetaE q (-((t / c : ℝ) : ℂ))‖ ^ 2 * Real.sin (α / 2) ^ 2 *
        ‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q ((t : ℂ) * u)‖ ^ 2) /
        (‖thetaE q (-(c : ℂ))‖ ^ 2 * ‖thetaE q ((t : ℂ) * u)‖ ^ 2 * ‖thetaE q (c : ℂ)‖ ^ 2 * ‖thetaE q (t : ℂ)‖ ^ 2) := by
    field_simp [hden1.ne', hden2.ne', hden3.ne', hden4.ne', hden5.ne', ht_pos.ne']
  rw [hLHS_eq, hRHS_eq]
  exact div_le_div_of_nonneg_right hgoal (by positivity)

theorem circle_estimate_theta {c ρ : ℝ} (hc0 : 0 < c) (hcr : c < ρ) (hr1 : ρ < 1)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) (hg : DifferentiableOn ℂ g unitDisk)
    (hdom : ∀ z ∈ annulus c, ‖f z‖ ≤ ‖g z‖) :
    (∑' k : ℕ, coeffX f g k * (ρ ^ 2) ^ k) ≤
      betaTheta c (ρ ^ 2) * (∑' k : ℕ, coeffY f g k * (ρ ^ 2) ^ k) := by
  set q : ℝ := c ^ 2
  set t : ℝ := ρ ^ 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; nlinarith
  have hρ0 : 0 < ρ := hc0.trans hcr
  have ht_lo : q < t := by dsimp only [q, t]; nlinarith
  have ht_hi : t < 1 := by dsimp only [t]; nlinarith
  set κ : ℝ := phiInf q c ^ 2
  set σ : ℝ := sigmaTheta c t
  have hσ_pos : 0 < σ := sigmaTheta_pos hc0 (hcr.trans hr1) ht_lo ht_hi
  have hσ_eq : σ = κ * (‖thetaE q (t : ℂ)‖ / ‖thetaE q (-(t : ℂ))‖) := by
    dsimp only [σ, sigmaTheta, κ]
    rw [← norm_div, thetaE_real_ratio hq0 hq1 ht_lo ht_hi]
    rw [show ‖(((1 - t) / (1 + t) * phiInf q (q * t) * phiInf q (q / t) : ℝ) : ℂ)‖ =
      (1 - t) / (1 + t) * phiInf q (q * t) * phiInf q (q / t) by
      have hp1 := phiInf_pos hq0.le hq1 (mul_nonneg hq0.le (hq0.trans ht_lo).le) (by nlinarith only [hq0, hq1, ht_lo, ht_hi])
      have hp2 := phiInf_pos hq0.le hq1 (div_nonneg hq0.le (hq0.trans ht_lo).le) ((div_lt_one (hq0.trans ht_lo)).mpr ht_lo)
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith [hq0.trans ht_lo])) hp1.le) hp2.le)]]
    dsimp only [q]; ring
  have hσ_lt1 : σ < 1 := by
    have hκ_pos : 0 < κ := sq_pos_of_pos (phiInf_pos hq0.le hq1 hc0.le (hcr.trans hr1))
    have hκ_le : κ < 1 := by
      have h1 := (phiInf_enclosure hq0.le hq1 hc0.le (hcr.trans hr1) 1).2
      simp only [Finset.prod_range_one, pow_zero, mul_one] at h1
      have hlt : (1 - c) / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have h0 : 0 < phiInf q c := phiInf_pos hq0.le hq1 hc0.le (hcr.trans hr1)
      dsimp only [κ]; nlinarith
    have hrat_pos : 0 < (1 - t) / (1 + t) := by positivity
    have hrat_le : (1 - t) / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hp1_le : phiInf q (q * t) ≤ 1 := by
      simpa using (phiInf_enclosure hq0.le hq1 (mul_nonneg hq0.le (hq0.trans ht_lo).le) (by nlinarith only [hq0, hq1, ht_lo, ht_hi]) 0).2
    have hp2_le : phiInf q (q / t) ≤ 1 := by
      simpa using (phiInf_enclosure hq0.le hq1 (div_nonneg hq0.le (hq0.trans ht_lo).le) ((div_lt_one (hq0.trans ht_lo)).mpr ht_lo) 0).2
    have hp1_0 : 0 < phiInf q (q * t) := phiInf_pos hq0.le hq1 (mul_nonneg hq0.le (hq0.trans ht_lo).le) (by nlinarith only [hq0, hq1, ht_lo, ht_hi])
    have hp2_0 : 0 < phiInf q (q / t) := phiInf_pos hq0.le hq1 (div_nonneg hq0.le (hq0.trans ht_lo).le) ((div_lt_one (hq0.trans ht_lo)).mpr ht_lo)
    dsimp only [σ, sigmaTheta]
    calc κ * ((1 - t) / (1 + t)) * phiInf q (q * t) * phiInf q (q / t)
        ≤ κ * ((1 - t) / (1 + t)) * 1 * 1 := by
            have := mul_le_mul hp1_le hp2_le hp2_0.le (by norm_num)
            have hk := mul_pos hκ_pos hrat_pos
            nlinarith
      _ = κ * ((1 - t) / (1 + t)) := by ring
      _ < 1 * 1 := mul_lt_mul'' hκ_le hrat_le hκ_pos.le hrat_pos.le
      _ = 1 := one_mul 1
  set S : ℝ := Real.sqrt (1 - σ ^ 2) / σ
  have hS0 : 0 ≤ S := by dsimp only [S]; positivity
  have hsqrt : Real.sqrt (1 + S ^ 2) = σ⁻¹ := by
    have h1 : 1 + S ^ 2 = (σ⁻¹) ^ 2 := by
      dsimp only [S]; rw [div_pow, Real.sq_sqrt (by nlinarith)]; field_simp [hσ_pos.ne']; ring
    rw [h1, Real.sqrt_sq (inv_nonneg.mpr hσ_pos.le)]
  have hbeta_eq : (1 - (Real.sqrt (1 + S ^ 2))⁻¹) / (1 + (Real.sqrt (1 + S ^ 2))⁻¹) =
      betaTheta c t := by
    rw [hsqrt, inv_inv]; rfl
  rw [← hbeta_eq]
  refine circle_estimate_of_chord_bound hc0 hcr hr1 hS0 hf hg hdom ?_
  intro ω hω_diff hω_bd θ φ
  set z₁ : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  set z₂ : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  set a : ℂ := ω z₁
  set b : ℂ := ω z₂
  have hz₁_mem : z₁ ∈ annulus c := by
    show c < ‖z₁‖ ∧ ‖z₁‖ < 1
    dsimp only [z₁]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ⟨hcr, hr1⟩
  have hz₂_mem : z₂ ∈ annulus c := by
    show c < ‖z₂‖ ∧ ‖z₂‖ < 1
    dsimp only [z₂]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact ⟨hcr, hr1⟩
  have hstrict : (∃ z ∈ annulus c, ‖ω z‖ = 1) ∨ (∀ z ∈ annulus c, ‖ω z‖ < 1) := by
    by_cases h : ∀ z ∈ annulus c, ‖ω z‖ < 1
    · exact Or.inr h
    · push Not at h; obtain ⟨z₀, hz₀, hge⟩ := h
      exact Or.inl ⟨z₀, hz₀, le_antisymm (hω_bd z₀ hz₀) hge⟩
  rcases hstrict with ⟨z₀, hz₀, hmax⟩ | hlt1
  · have hb1_le : ‖b‖ ≤ 1 := hω_bd z₂ hz₂_mem
    have hann_open : IsOpen (annulus c) := by
      have : annulus c = Metric.ball (0 : ℂ) 1 ∩ (Metric.closedBall (0 : ℂ) c)ᶜ := by
        ext z; simp [annulus, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]
      rw [this]; exact Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
    have hann_conn : IsPreconnected (annulus c) := by
      have hsub : annulus c = (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))) ''
          (Set.Ioo c 1 ×ˢ Set.univ) := by
        ext w; constructor
        · intro hw
          refine ⟨(‖w‖, Complex.arg w), ⟨hw, Set.mem_univ _⟩, ?_⟩
          dsimp only
          rw [mul_comm Complex.I]
          exact Complex.norm_mul_exp_arg_mul_I w
        · rintro ⟨⟨r, s⟩, ⟨hr, _⟩, rfl⟩
          show c < ‖(r : ℂ) * Complex.exp (Complex.I * (s : ℂ))‖ ∧
            ‖(r : ℂ) * Complex.exp (Complex.I * (s : ℂ))‖ < 1
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0.trans hr.1).le,
            mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr
      rw [hsub]
      exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hann_conn hann_open hω_diff hz₀
      fun z hz => by show ‖ω z‖ ≤ ‖ω z₀‖; rw [hmax]; exact hω_bd z hz
    have heq : a = b := (hconst hz₁_mem).trans (hconst hz₂_mem).symm
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg S) (sq_nonneg _))
      (by nlinarith [hb1_le, norm_nonneg b])) (by nlinarith [hb1_le, norm_nonneg b])
  have ha1 : ‖a‖ < 1 := hlt1 z₁ hz₁_mem
  have hb1 : ‖b‖ < 1 := hlt1 z₂ hz₂_mem
  set α : ℝ := θ - φ
  set u : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  by_cases hu1 : u = 1
  · -- Then e^{iθ} = e^{iφ}, so z₁ = z₂ and LHS = 0 ≤ RHS.
    have hz_eq : z₁ = z₂ := by
      dsimp only [z₁, z₂]; congr 1
      have hdiv : Complex.exp (Complex.I * (θ : ℂ)) / Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_sub, show Complex.I * (θ : ℂ) - Complex.I * (φ : ℂ) = Complex.I * (α : ℂ) by dsimp only [α]; push_cast; ring]
        exact hu1
      exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp hdiv
    dsimp only [a, b]; rw [hz_eq, sub_self, norm_zero, zero_pow two_ne_zero]
    have hbd1 : ‖ω z₂‖ ≤ 1 := hω_bd z₂ hz₂_mem
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg S) (sq_nonneg _))
      (by nlinarith only [hbd1, norm_nonneg (ω z₂)])) (by nlinarith only [hbd1, norm_nonneg (ω z₂)])
  · -- Apply Möbius composition, rotation, and Schuster's upper bound.
    set rot : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hrot_n : ‖rot‖ = 1 := by dsimp only [rot]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    set ψ : ℂ → ℂ := fun z => (ω (rot * z) - b) / (1 - conj b * ω (rot * z))
    have hrot_mem : ∀ z ∈ annulus c, rot * z ∈ annulus c := fun z hz => by
      show c < ‖rot * z‖ ∧ ‖rot * z‖ < 1
      rw [norm_mul, hrot_n, one_mul]; exact hz
    have hann_open' : IsOpen (annulus c) := by
      have : annulus c = Metric.ball (0 : ℂ) 1 ∩ (Metric.closedBall (0 : ℂ) c)ᶜ := by
        ext w; simp [annulus, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]
      rw [this]; exact Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl
    have hψ_diff : DifferentiableOn ℂ ψ (annulus c) := fun z hz => by
      have hωz := hω_diff.differentiableAt (hann_open'.mem_nhds (hrot_mem z hz))
      have hcomp := hωz.comp z ((differentiableAt_const rot).mul differentiableAt_id)
      have hden_ne : 1 - conj b * ω (rot * z) ≠ 0 := by
        intro h0; have : ‖conj b * ω (rot * z)‖ = 1 := by rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        rw [norm_mul, RCLike.norm_conj] at this
        have := hω_bd _ (hrot_mem z hz); nlinarith [norm_nonneg b, norm_nonneg (ω (rot * z))]
      exact ((hcomp.sub (differentiableAt_const b)).div
        ((differentiableAt_const 1).sub (hcomp.const_mul (conj b))) hden_ne).differentiableWithinAt
    have hmob_id : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
        ‖1 - conj y * x‖ ^ 2 - ‖x - y‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
      intro x y _ _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      rw [show (1 - conj y * x) = 1 - conj y * x from rfl]
      rw [Complex.normSq_sub, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
        Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hre : (1 * conj (conj y * x)).re = (x * conj y).re := by
        simp [map_mul, mul_comm]
      rw [hre]; ring
    have hψ_bd : ∀ z ∈ annulus c, ‖ψ z‖ ≤ 1 := fun z hz => by
      dsimp only [ψ]
      have hden_pos : 0 < ‖1 - conj b * ω (rot * z)‖ := norm_pos_iff.mpr fun h0 => by
        have : ‖conj b * ω (rot * z)‖ = 1 := by rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        rw [norm_mul, RCLike.norm_conj] at this
        have := hω_bd _ (hrot_mem z hz); nlinarith [norm_nonneg b, norm_nonneg (ω (rot * z))]
      rw [norm_div, div_le_one hden_pos]
      have hid := hmob_id (ω (rot * z)) b (hlt1 _ (hrot_mem z hz)) hb1
      have hnn : 0 ≤ (1 - ‖ω (rot * z)‖ ^ 2) * (1 - ‖b‖ ^ 2) :=
        mul_nonneg (by nlinarith [hω_bd _ (hrot_mem z hz), norm_nonneg (ω (rot * z))])
          (by nlinarith [hb1, norm_nonneg b])
      nlinarith [norm_nonneg (ω (rot * z) - b), norm_nonneg (1 - conj b * ω (rot * z))]
    have hψ_zero : ψ (ρ : ℂ) = 0 := by
      dsimp only [ψ]; rw [show rot * (ρ : ℂ) = z₂ by dsimp only [rot, z₂]; ring]; simp [b]
    have hsch := schuster_upper_bound hc0 hcr hr1 hψ_diff hψ_bd hψ_zero hu hu1
    rw [show ψ ((ρ : ℂ) * u) = (a - b) / (1 - conj b * a) by
      dsimp only [ψ, a]
      congr 2
      · dsimp only [rot, u, z₁]
        rw [show Complex.exp (Complex.I * (φ : ℂ)) * ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
          (ρ : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (α : ℂ))) by ring,
          ← Complex.exp_add]
        congr 2; dsimp only [α]; push_cast; ring
      · dsimp only [rot, u, z₁]
        rw [show Complex.exp (Complex.I * (φ : ℂ)) * ((ρ : ℂ) * Complex.exp (Complex.I * (α : ℂ))) =
          (ρ : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (α : ℂ))) by ring,
          ← Complex.exp_add]
        congr 2; dsimp only [α]; push_cast; ring] at hsch
    -- Square Schuster bound: M² = (q/t) * (E(-t/c)² / E(-c)²) * (|E(u)|² / |E(tu)|²)
    set M : ℝ := (c / ρ) * (‖thetaE q (-((t / c : ℝ) : ℂ))‖ / ‖thetaE q (-(c : ℂ))‖) *
      (‖thetaE q u‖ / ‖thetaE q ((t : ℂ) * u)‖)
    have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
    have hM_sq : ‖a - b‖ ^ 2 ≤ M ^ 2 * ‖1 - conj b * a‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hsch 2
      rw [norm_div, div_pow] at hsq
      have hden_pos : 0 < ‖1 - conj b * a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h0 => by
        have : ‖conj b * a‖ = 1 := by rw [sub_eq_zero.mp h0 |>.symm, norm_one]
        rw [norm_mul, RCLike.norm_conj] at this
        nlinarith [ha1, hb1, norm_nonneg a, norm_nonneg b])
      exact (div_le_iff₀ hden_pos).mp hsq
    -- Rewrite |1 - conj b * a|^2 = |a - b|^2 + (1 - |a|^2)(1 - |b|^2)
    have hdiff_id := hmob_id a b ha1 hb1
    -- Show M² ≤ (S² sin²(α/2)) / (1 + S² sin²(α/2)) via chord_M_bound
    have hM_chord : M ^ 2 * (1 + S ^ 2 * Real.sin (α / 2) ^ 2) ≤ S ^ 2 * Real.sin (α / 2) ^ 2 :=
      chord_M_bound hc0 hcr hr1 rfl hσ_pos hσ_lt1 (by rw [hσ_eq])
    -- Combine hM_sq, hdiff_id, and hM_chord!
    have h2 := mul_le_mul_of_nonneg_right hM_chord (sq_nonneg ‖1 - conj b * a‖)
    have h3 := mul_le_mul_of_nonneg_right hM_sq
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg S) (sq_nonneg (Real.sin (α / 2)))))
    have hcomb : ‖a - b‖ ^ 2 * (1 + S ^ 2 * Real.sin (α / 2) ^ 2) ≤
        S ^ 2 * Real.sin (α / 2) ^ 2 * ‖1 - conj b * a‖ ^ 2 := by
      have heq_m : M ^ 2 * ‖1 - conj b * a‖ ^ 2 * (1 + S ^ 2 * Real.sin (α / 2) ^ 2) =
          M ^ 2 * (1 + S ^ 2 * Real.sin (α / 2) ^ 2) * ‖1 - conj b * a‖ ^ 2 := by ring
      linarith only [h2, h3, heq_m]
    have hdiff_eq : ‖1 - conj b * a‖ ^ 2 = ‖a - b‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
      linarith only [hdiff_id]
    rw [hdiff_eq] at hcomb
    have hgen : ∀ x y z : ℝ, x * (1 + y) ≤ y * (x + z) → x ≤ y * z := fun x y z h => by linarith
    have hfin := hgen (‖a - b‖ ^ 2) (S ^ 2 * Real.sin (α / 2) ^ 2)
      ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) hcomb
    rwa [← mul_assoc] at hfin

/-! ### 5. Terminal-Interval Linear Lower Bound (Wikström 2026, Lemma 6.1) -/

/-- For `0 < p < 1`, `t ↦ χ(pt) χ(p/t)` is monotone increasing on `(p, 1)`. -/
lemma chi_pair_mono {p R t : ℝ} (hp0 : 0 < p) (hpR : p < R) (hRt : R ≤ t) (ht1 : t < 1) :
    ((1 - p * R) / (1 + p * R)) * ((1 - p / R) / (1 + p / R)) ≤
      ((1 - p * t) / (1 + p * t)) * ((1 - p / t) / (1 + p / t)) := by
  have hR0 : 0 < R := hp0.trans hpR
  have ht0 : 0 < t := hR0.trans_le hRt
  have heq : ∀ x : ℝ, 0 < x →
      ((1 - p * x) / (1 + p * x)) * ((1 - p / x) / (1 + p / x)) =
        (1 + p ^ 2 - p * (x + x⁻¹)) / (1 + p ^ 2 + p * (x + x⁻¹)) := by
    intro x hx
    have h1 : 1 + p * x ≠ 0 := by positivity
    have h2 : 1 + p / x ≠ 0 := by positivity
    have h3 : 1 + p ^ 2 + p * (x + x⁻¹) ≠ 0 := by positivity
    field_simp [hx.ne', h1, h2, h3]; ring
  rw [heq R hR0, heq t ht0]
  have hsum : t + t⁻¹ ≤ R + R⁻¹ := by
    have hdiff : (R + R⁻¹) - (t + t⁻¹) = (t - R) * (1 - R * t) / (R * t) := by
      field_simp [hR0.ne', ht0.ne']; ring
    have hnn : 0 ≤ (t - R) * (1 - R * t) / (R * t) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (1 + p ^ 2 - p * (t + t⁻¹)) * (1 + p ^ 2 + p * (R + R⁻¹)) -
      (1 + p ^ 2 - p * (R + R⁻¹)) * (1 + p ^ 2 + p * (t + t⁻¹)) =
      2 * p * (1 + p ^ 2) * ((R + R⁻¹) - (t + t⁻¹)) := by ring
  have hnn : 0 ≤ 2 * p * (1 + p ^ 2) * ((R + R⁻¹) - (t + t⁻¹)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- For `0 < q < R ≤ t < 1`, `Φ(q R) Φ(q / R) ≤ Φ(q t) Φ(q / t)`. -/
lemma phiInf_pair_mono {q R t : ℝ} (hq0 : 0 < q) (hqR : q < R) (hRt : R ≤ t) (ht1 : t < 1) :
    phiInf q (q * R) * phiInf q (q / R) ≤ phiInf q (q * t) * phiInf q (q / t) := by
  have hq1 : q < 1 := hqR.trans (hRt.trans_lt ht1)
  have hR0 : 0 < R := hq0.trans hqR
  have ht0 : 0 < t := hR0.trans_le hRt
  have hlimL := (phiInf_tendsto_partial hq0.le hq1 (by positivity : 0 ≤ q * R)).mul
    (phiInf_tendsto_partial hq0.le hq1 (by positivity : 0 ≤ q / R))
  have hlimR := (phiInf_tendsto_partial hq0.le hq1 (by positivity : 0 ≤ q * t)).mul
    (phiInf_tendsto_partial hq0.le hq1 (by positivity : 0 ≤ q / t))
  refine le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun n _ => ?_) (fun n _ => ?_)
  · have hqn : q ^ (n + 1) ≤ q := by
      rw [pow_succ']; exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
    have h1 : q * R * q ^ n < 1 := by
      have : q * R * q ^ n = q ^ (n + 1) * R := by rw [pow_succ']; ring
      rw [this]; nlinarith
    have h2 : q / R * q ^ n < 1 := by
      have : q / R * q ^ n = q ^ (n + 1) / R := by rw [pow_succ']; ring
      rw [this]; exact (div_lt_one hR0).mpr (by linarith)
    exact mul_nonneg (div_nonneg (by linarith) (by positivity))
      (div_nonneg (by linarith) (by positivity))
  · have hpn : q ^ (n + 1) < R := by
      have : q ^ (n + 1) ≤ q := by rw [pow_succ']; exact mul_le_of_le_one_right hq0.le (pow_le_one₀ hq0.le hq1.le)
      linarith
    simpa only [show q * R * q ^ n = q ^ (n + 1) * R by rw [pow_succ']; ring,
      show q / R * q ^ n = q ^ (n + 1) / R by rw [pow_succ']; ring,
      show q * t * q ^ n = q ^ (n + 1) * t by rw [pow_succ']; ring,
      show q / t * q ^ n = q ^ (n + 1) / t by rw [pow_succ']; ring]
      using chi_pair_mono (pow_pos hq0 (n + 1)) hpn hRt ht1

/-- Wikström 2026, Lemma 6.1: for `0 < c < 1`, `c² < R ≤ t < 1`,
`1 - betaTheta c t ≥ γ_R * (1 - t)` where
`κ_R = (κ / 2) * Φ(q R) * Φ(q / R)` and `γ_R = 2 * κ_R / (1 + κ_R * (1 - R))`. -/
theorem one_sub_betaTheta_ge_linear {c R t : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hRq : c ^ 2 < R) (hRt : R ≤ t) (ht1 : t < 1) :
    let κR := (phiInf (c ^ 2) c ^ 2 / 2) * phiInf (c ^ 2) (c ^ 2 * R) * phiInf (c ^ 2) (c ^ 2 / R)
    let γR := 2 * κR / (1 + κR * (1 - R))
    γR * (1 - t) ≤ 1 - betaTheta c t := by
  intro κR γR
  have hq0 : 0 < c ^ 2 := by positivity
  have hq1 : c ^ 2 < 1 := by nlinarith
  have hpair := phiInf_pair_mono hq0 hRq hRt ht1
  have hκR_pos : 0 < κR := by
    have h1 : 0 < phiInf (c ^ 2) c := phiInf_pos hq0.le hq1 hc0.le hc1
    have h2 : 0 < phiInf (c ^ 2) (c ^ 2 * R) :=
      phiInf_pos hq0.le hq1 (mul_nonneg hq0.le (hq0.trans hRq).le) (by nlinarith [hRq, hRt, ht1])
    have h3 : 0 < phiInf (c ^ 2) (c ^ 2 / R) :=
      phiInf_pos hq0.le hq1 (div_nonneg hq0.le (hq0.trans hRq).le) ((div_lt_one (hq0.trans hRq)).mpr hRq)
    dsimp only [κR]; positivity
  have hσ_ge : κR * (1 - t) ≤ sigmaTheta c t := by
    unfold sigmaTheta; dsimp only [κR]
    have hhalf : (1 : ℝ) / 2 ≤ 1 / (1 + t) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have hpR_nn : 0 ≤ phiInf (c ^ 2) (c ^ 2 * R) * phiInf (c ^ 2) (c ^ 2 / R) :=
      mul_nonneg (phiInf_pos hq0.le hq1 (mul_nonneg hq0.le (hq0.trans hRq).le) (by nlinarith [hRq, hRt, ht1])).le
        (phiInf_pos hq0.le hq1 (div_nonneg hq0.le (hq0.trans hRq).le) ((div_lt_one (hq0.trans hRq)).mpr hRq)).le
    have h1mt : 0 ≤ 1 - t := by linarith
    calc (phiInf (c ^ 2) c ^ 2 / 2) * phiInf (c ^ 2) (c ^ 2 * R) * phiInf (c ^ 2) (c ^ 2 / R) * (1 - t)
        = phiInf (c ^ 2) c ^ 2 * ((1 - t) * (1 / 2)) * (phiInf (c ^ 2) (c ^ 2 * R) * phiInf (c ^ 2) (c ^ 2 / R)) := by ring
      _ ≤ phiInf (c ^ 2) c ^ 2 * ((1 - t) * (1 / (1 + t))) * (phiInf (c ^ 2) (c ^ 2 * t) * phiInf (c ^ 2) (c ^ 2 / t)) := by
          gcongr
      _ = _ := by ring
  have hσ_pos := sigmaTheta_pos hc0 hc1 (hRq.trans_le hRt) ht1
  have h1mβ : 1 - betaTheta c t = 2 * sigmaTheta c t / (1 + sigmaTheta c t) := by
    unfold betaTheta; field_simp [show 1 + sigmaTheta c t ≠ 0 by linarith]; ring
  rw [h1mβ]
  have hstep1 : 2 * κR * (1 - t) / (1 + κR * (1 - R)) ≤ 2 * (κR * (1 - t)) / (1 + κR * (1 - t)) := by
    have hden1 : 0 < 1 + κR * (1 - R) := by nlinarith
    have hden2 : 0 < 1 + κR * (1 - t) := by nlinarith
    have hnum_nn : 0 ≤ 2 * κR * (1 - t) := by nlinarith
    have hden_le : 1 + κR * (1 - t) ≤ 1 + κR * (1 - R) := by nlinarith
    rw [show 2 * (κR * (1 - t)) = 2 * κR * (1 - t) by ring]
    exact div_le_div_of_nonneg_left hnum_nn hden2 hden_le
  calc γR * (1 - t)
      = 2 * κR * (1 - t) / (1 + κR * (1 - R)) := by dsimp only [γR]; ring
    _ ≤ 2 * (κR * (1 - t)) / (1 + κR * (1 - t)) := hstep1
    _ ≤ 2 * sigmaTheta c t / (1 + sigmaTheta c t) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith

end Korenblum68a
