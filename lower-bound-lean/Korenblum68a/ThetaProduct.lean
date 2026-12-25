module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Jacobi-Type Annulus Theta Function and Annulus Cauchy Theorem

Self-contained development of the annulus theta product
`thetaE q w = (1 - w) * ∏' n : ℕ, (1 - q^(n+1) * w) * ∏' n : ℕ, (1 - q^(n+1) / w)`,
the positive ratio product `phiInf q x = ∏' n : ℕ, (1 - x * q^n) / (1 + x * q^n)`,
the elementary annulus Cauchy theorem (via FTC in radius), the two theta addition
identities (Wikström 2026, Lemma 4.2), and elementary `phiInf` truncation bounds.
-/

open MeasureTheory Filter Topology
open scoped Real BigOperators ComplexConjugate

@[expose] public section

namespace Korenblum68a

/-! ### 1. Elementary norm bound for infinite products `∏ (1 + z_n)` -/

private lemma norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖(∏ i ∈ s, (1 + z i)) - 1‖ ≤ Real.exp (∑ i ∈ s, ‖z i‖) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P : ℂ := ∏ i ∈ s, (1 + z i)
    set S : ℝ := ∑ i ∈ s, ‖z i‖
    have hP : ‖P - 1‖ ≤ Real.exp S - 1 := ih
    have hP_norm : ‖P‖ ≤ Real.exp S := by
      have := norm_add_le (P - 1) 1
      simp only [sub_add_cancel, norm_one] at this
      linarith
    have hz_exp : 1 + ‖z a‖ ≤ Real.exp ‖z a‖ := by linarith [Real.add_one_le_exp ‖z a‖]
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
    have h1 : (1 + z a) * P - 1 = z a * P + (P - 1) := by ring
    calc ‖(1 + z a) * P - 1‖
        = ‖z a * P + (P - 1)‖ := by rw [h1]
      _ ≤ ‖z a‖ * ‖P‖ + ‖P - 1‖ := by
          simpa [norm_mul] using norm_add_le (z a * P) (P - 1)
      _ ≤ ‖z a‖ * Real.exp S + (Real.exp S - 1) := by
          gcongr
      _ = (1 + ‖z a‖) * Real.exp S - 1 := by ring
      _ ≤ Real.exp ‖z a‖ * Real.exp S - 1 := by gcongr
      _ = Real.exp (‖z a‖ + S) - 1 := by rw [Real.exp_add]

private lemma norm_prod_one_sub_ge_exp {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ (1 / 2 : ℝ)) :
    Real.exp (-2 * ∑ i ∈ s, ‖z i‖) ≤ ‖∏ i ∈ s, (1 - z i)‖ := by
  have h1 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → Real.exp (-2 * t) ≤ 1 - t := by
    intro t ht0 ht1
    -- Equivalent to 1 ≤ (1 - t) * exp(2t); using exp(2t) ≥ 1 + 2t, wait need exp(-2t) ≤ 1-t:
    -- Since e^u ≥ 1 + u, take u = 2t: (1 - t) * (1 + 2t) = 1 + t - 2t^2 = 1 + t(1 - 2t) ≥ 1!
    have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
    have hlin : 1 + 2 * t ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    have hmul : 1 ≤ (1 - t) * Real.exp (2 * t) := by
      calc (1 : ℝ) ≤ 1 + t * (1 - 2 * t) := by nlinarith
        _ = (1 - t) * (1 + 2 * t) := by ring
        _ ≤ (1 - t) * Real.exp (2 * t) := by nlinarith
    have heq : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
      rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    rw [heq, inv_le_iff_one_le_mul₀' hpos]
    linarith [hmul]
  rw [Finset.mul_sum, Real.exp_sum, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
  calc Real.exp (-2 * ‖z i‖) ≤ 1 - ‖z i‖ := h1 ‖z i‖ (norm_nonneg _) (hz i hi)
    _ ≤ ‖(1 : ℂ) - z i‖ := by simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (z i)

/-! ### 2. Entire Half-Product `thetaP q w = ∏' n : ℕ, (1 - q^(n+1) * w)` -/

/-- Entire half-product `∏_{n ≥ 0} (1 - q^{n+1} w)`. -/
noncomputable def thetaP (q : ℝ) (w : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - (q : ℂ) ^ (n + 1) * w)

lemma thetaP_summable_norm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    Summable (fun n : ℕ => ‖-((q : ℂ) ^ (n + 1) * w)‖) := by
  have h : (fun n : ℕ => ‖-((q : ℂ) ^ (n + 1) * w)‖) =
      fun n : ℕ => (q * ‖w‖) * q ^ n := by
    ext n
    rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
    ring
  rw [h]
  exact (summable_geometric_of_lt_one hq0 hq1).mul_left (q * ‖w‖)

lemma thetaP_multipliable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    Multipliable (fun n : ℕ => (1 - (q : ℂ) ^ (n + 1) * w)) := by
  have h := multipliable_one_add_of_summable (thetaP_summable_norm hq0 hq1 w)
  exact h.congr fun n => by ring

lemma thetaP_hasProd {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    HasProd (fun n : ℕ => (1 - (q : ℂ) ^ (n + 1) * w)) (thetaP q w) :=
  (thetaP_multipliable hq0 hq1 w).hasProd

lemma thetaP_tendsto_partial {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * w))
      atTop (𝓝 (thetaP q w)) :=
  (thetaP_hasProd hq0 hq1 w).tendsto_prod_nat

lemma thetaP_conj {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    thetaP q (conj w) = conj (thetaP q w) := by
  have h := (Complex.continuous_conj.tendsto (thetaP q w)).comp (thetaP_tendsto_partial hq0 hq1 w)
  have h' : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * conj w))
      atTop (𝓝 (conj (thetaP q w))) := by
    refine h.congr fun N => ?_
    simp [map_prod, map_sub, map_one, map_mul, map_pow]
  exact tendsto_nhds_unique (thetaP_tendsto_partial hq0 hq1 (conj w)) h'

lemma thetaP_zero (q : ℝ) : thetaP q 0 = 1 := by
  unfold thetaP
  simp

/-- Shift equation `thetaP q w = (1 - q * w) * thetaP q (q * w)`. -/
lemma thetaP_shift {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    thetaP q w = (1 - (q : ℂ) * w) * thetaP q ((q : ℂ) * w) := by
  have h1 := ((continuous_const_mul (1 - (q : ℂ) * w)).tendsto (thetaP q ((q : ℂ) * w))).comp
    (thetaP_tendsto_partial hq0 hq1 ((q : ℂ) * w))
  have h2 : Tendsto (fun N : ℕ => ∏ n ∈ Finset.range (N + 1), (1 - (q : ℂ) ^ (n + 1) * w))
      atTop (𝓝 (thetaP q w)) :=
    (thetaP_tendsto_partial hq0 hq1 w).comp (tendsto_add_atTop_nat 1)
  have heq : (fun N : ℕ => ∏ n ∈ Finset.range (N + 1), (1 - (q : ℂ) ^ (n + 1) * w)) =
      fun N : ℕ => (1 - (q : ℂ) * w) *
        ∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * ((q : ℂ) * w)) := by
    ext N
    rw [Finset.prod_range_succ']
    simp only [zero_add, pow_one, mul_comm _ (1 - (q : ℂ) * w)]
    congr 1
    refine Finset.prod_congr rfl fun n _ => ?_
    ring
  rw [heq] at h2
  exact tendsto_nhds_unique h2 h1

/-- Nonvanishing of `thetaP q w` when no factor vanishes. -/
lemma thetaP_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {w : ℂ}
    (hne : ∀ n : ℕ, (q : ℂ) ^ (n + 1) * w ≠ 1) : thetaP q w ≠ 0 := by
  -- Pick N so that q^(N+1) * ‖w‖ ≤ 1/2.
  have hlim : Tendsto (fun n : ℕ => q ^ (n + 1) * ‖w‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1) |>.mul_const ‖w‖
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num))
  have hsmall : ∀ n : ℕ, N ≤ n → ‖(q : ℂ) ^ (n + 1) * w‖ ≤ 1 / 2 := by
    intro n hn
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
    exact hd.le
  -- Factor off the first N terms:
  have hpre : (∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * w)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ => sub_ne_zero.mpr (hne n).symm
  -- Tail partial products are uniformly bounded below by exp(-2 * ∑_{n≥N} q^(n+1)‖w‖) > 0:
  set Tsum : ℝ := ∑' k : ℕ, q ^ (N + k + 1) * ‖w‖
  have hT_sum : Summable (fun k : ℕ => q ^ (N + k + 1) * ‖w‖) := by
    have : (fun k : ℕ => q ^ (N + k + 1) * ‖w‖) = fun k => (q ^ (N + 1) * ‖w‖) * q ^ k := by
      ext k; ring
    rw [this]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hbd : ∀ M : ℕ, Real.exp (-2 * Tsum) ≤
      ‖∏ k ∈ Finset.range M, (1 - (q : ℂ) ^ (N + k + 1) * w)‖ := by
    intro M
    calc Real.exp (-2 * Tsum)
        ≤ Real.exp (-2 * ∑ k ∈ Finset.range M, ‖(q : ℂ) ^ (N + k + 1) * w‖) := by
          apply Real.exp_le_exp.mpr
          have hle : ∑ k ∈ Finset.range M, ‖(q : ℂ) ^ (N + k + 1) * w‖ ≤ Tsum := by
            have heq : ∑ k ∈ Finset.range M, ‖(q : ℂ) ^ (N + k + 1) * w‖ =
                ∑ k ∈ Finset.range M, q ^ (N + k + 1) * ‖w‖ := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
            rw [heq]
            exact hT_sum.sum_le_tsum (Finset.range M) fun k _ => by positivity
          linarith
      _ ≤ ‖∏ k ∈ Finset.range M, (1 - (q : ℂ) ^ (N + k + 1) * w)‖ :=
          norm_prod_one_sub_ge_exp _ _ fun k _ => hsmall (N + k) (by omega)
  have hsplit : ∀ M : ℕ,
      ‖∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * w)‖ * Real.exp (-2 * Tsum) ≤
      ‖∏ n ∈ Finset.range (N + M), (1 - (q : ℂ) ^ (n + 1) * w)‖ := by
    intro M
    rw [Finset.prod_range_add, norm_mul]
    exact mul_le_mul_of_nonneg_left (hbd M) (norm_nonneg _)
  have hlim_norm : Tendsto (fun M : ℕ => ‖∏ n ∈ Finset.range (N + M), (1 - (q : ℂ) ^ (n + 1) * w)‖)
      atTop (𝓝 ‖thetaP q w‖) :=
    (((thetaP_tendsto_partial hq0 hq1 w).comp (tendsto_add_atTop_nat N)).norm).congr fun M => by
      dsimp only [Function.comp_def]; rw [Nat.add_comm]
  have hge : ‖∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * w)‖ * Real.exp (-2 * Tsum) ≤
      ‖thetaP q w‖ :=
    ge_of_tendsto hlim_norm (Eventually.of_forall hsplit)
  have hpos : 0 < ‖∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * w)‖ * Real.exp (-2 * Tsum) :=
    mul_pos (norm_pos_iff.mpr hpre) (Real.exp_pos _)
  exact norm_pos_iff.mp (hpos.trans_le hge)

lemma thetaP_eq_zero_iff {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    thetaP q w = 0 ↔ ∃ n : ℕ, (q : ℂ) ^ (n + 1) * w = 1 := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    exact thetaP_ne_zero hq0 hq1 hall h
  · rintro ⟨n, hn⟩
    have hmul := thetaP_tendsto_partial hq0 hq1 w
    have hzero : ∀ N : ℕ, n < N →
        ∏ k ∈ Finset.range N, (1 - (q : ℂ) ^ (k + 1) * w) = 0 := fun N hN =>
      Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by rw [hn, sub_self])
    have hev : (fun N : ℕ => ∏ k ∈ Finset.range N, (1 - (q : ℂ) ^ (k + 1) * w)) =ᶠ[atTop] fun _ => 0 :=
      eventually_atTop.mpr ⟨n + 1, fun N hN => hzero N (by omega)⟩
    exact tendsto_nhds_unique (hmul.congr' hev) tendsto_const_nhds

/-- Holomorphicity of the entire half-product `thetaP q`. -/
lemma thetaP_differentiable {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Differentiable ℂ (thetaP q) := by
  intro w₀
  set R : ℝ := ‖w₀‖ + 1
  have hR_pos : 0 < R := by positivity
  set F : ℕ → ℂ → ℂ := fun N w => ∏ n ∈ Finset.range N, (1 - (q : ℂ) ^ (n + 1) * w)
  -- Uniform convergence of F N → thetaP q on ball 0 R:
  have hU : TendstoUniformlyOn F (thetaP q) atTop (Metric.ball (0 : ℂ) R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set C : ℝ := Real.exp (q * R / (1 - q))
    have hC_pos : 0 < C := Real.exp_pos _
    have htail_lim : Tendsto (fun N : ℕ => q ^ (N + 1) * R / (1 - q)) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat 1)
      simpa using (this.mul_const R).div_const (1 - q)
    have hexp_lim : Tendsto (fun N : ℕ => C * (Real.exp (q ^ (N + 1) * R / (1 - q)) - 1))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => Real.exp (q ^ (N + 1) * R / (1 - q)) - 1) atTop (𝓝 0) := by
        simpa [Real.exp_zero] using
          ((Real.continuous_exp.tendsto 0).comp htail_lim).sub (tendsto_const_nhds (x := (1 : ℝ)))
      simpa using h1.const_mul C
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hexp_lim ε hε
    filter_upwards [eventually_ge_atTop N₀] with N hN w hw
    have hN_lt : C * (Real.exp (q ^ (N + 1) * R / (1 - q)) - 1) < ε := by
      have hpos : 0 ≤ C * (Real.exp (q ^ (N + 1) * R / (1 - q)) - 1) := by
        apply mul_nonneg hC_pos.le
        have : 0 ≤ q ^ (N + 1) * R / (1 - q) := div_nonneg (by positivity) (by linarith)
        linarith [Real.one_le_exp this]
      have hd := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hpos] at hd
      exact hd
    have hwR : ‖w‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hw : ‖w‖ < R).le
    have hFN_norm : ‖F N w‖ ≤ C := by
      have hsum : ∑ n ∈ Finset.range N, ‖-((q : ℂ) ^ (n + 1) * w)‖ ≤ q * R / (1 - q) := by
        have h1 : ∑ n ∈ Finset.range N, ‖-((q : ℂ) ^ (n + 1) * w)‖ ≤
            ∑ n ∈ Finset.range N, (q * R) * q ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
          calc q ^ (n + 1) * ‖w‖ ≤ q ^ (n + 1) * R := by gcongr
            _ = (q * R) * q ^ n := by ring
        calc ∑ n ∈ Finset.range N, ‖-((q : ℂ) ^ (n + 1) * w)‖
            ≤ ∑ n ∈ Finset.range N, (q * R) * q ^ n := h1
          _ ≤ ∑' n : ℕ, (q * R) * q ^ n :=
              ((summable_geometric_of_lt_one hq0 hq1).mul_left _).sum_le_tsum _ fun _ _ => by positivity
          _ = (q * R) * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
          _ = q * R / (1 - q) := by ring
      have h := norm_prod_one_add_sub_one_le (Finset.range N) (fun n => -((q : ℂ) ^ (n + 1) * w))
      have heq : F N w = ∏ n ∈ Finset.range N, (1 + -((q : ℂ) ^ (n + 1) * w)) := by
        refine Finset.prod_congr rfl fun n _ => by ring
      rw [← heq] at h
      have htri := norm_add_le (F N w - 1) 1
      simp only [sub_add_cancel, norm_one] at htri
      calc ‖F N w‖ ≤ Real.exp (∑ n ∈ Finset.range N, ‖-((q : ℂ) ^ (n + 1) * w)‖) := by linarith
        _ ≤ Real.exp (q * R / (1 - q)) := Real.exp_le_exp.mpr hsum
    have hdiff_M : ∀ M : ℕ,
        ‖F (N + M) w - F N w‖ ≤ C * (Real.exp (q ^ (N + 1) * R / (1 - q)) - 1) := by
      intro M
      have hsplit : F (N + M) w = F N w * ∏ k ∈ Finset.range M, (1 + -((q : ℂ) ^ (N + k + 1) * w)) := by
        dsimp only [F]
        rw [Finset.prod_range_add]
        congr 1
      rw [hsplit, show F N w * (∏ k ∈ Finset.range M, (1 + -((q : ℂ) ^ (N + k + 1) * w))) - F N w =
        F N w * ((∏ k ∈ Finset.range M, (1 + -((q : ℂ) ^ (N + k + 1) * w))) - 1) by ring, norm_mul]
      have htail_le : ‖(∏ k ∈ Finset.range M, (1 + -((q : ℂ) ^ (N + k + 1) * w))) - 1‖ ≤
          Real.exp (q ^ (N + 1) * R / (1 - q)) - 1 := by
        refine (norm_prod_one_add_sub_one_le _ _).trans ?_
        have hsum : ∑ k ∈ Finset.range M, ‖-((q : ℂ) ^ (N + k + 1) * w)‖ ≤
            q ^ (N + 1) * R / (1 - q) := by
          have h1 : ∑ k ∈ Finset.range M, ‖-((q : ℂ) ^ (N + k + 1) * w)‖ ≤
              ∑ k ∈ Finset.range M, (q ^ (N + 1) * R) * q ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0]
            calc q ^ (N + k + 1) * ‖w‖ ≤ q ^ (N + k + 1) * R := by gcongr
              _ = (q ^ (N + 1) * R) * q ^ k := by ring
          calc ∑ k ∈ Finset.range M, ‖-((q : ℂ) ^ (N + k + 1) * w)‖
              ≤ ∑ k ∈ Finset.range M, (q ^ (N + 1) * R) * q ^ k := h1
            _ ≤ ∑' k : ℕ, (q ^ (N + 1) * R) * q ^ k :=
                ((summable_geometric_of_lt_one hq0 hq1).mul_left _).sum_le_tsum _ fun _ _ => by positivity
            _ = (q ^ (N + 1) * R) * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
            _ = q ^ (N + 1) * R / (1 - q) := by ring
        linarith [Real.exp_le_exp.mpr hsum]
      exact mul_le_mul hFN_norm htail_le (norm_nonneg _) hC_pos.le
    have hlim_d : Tendsto (fun M : ℕ => ‖F (N + M) w - F N w‖) atTop (𝓝 ‖thetaP q w - F N w‖) :=
      ((((thetaP_tendsto_partial hq0 hq1 w).comp (tendsto_add_atTop_nat N)).congr fun M => by
        dsimp only [Function.comp_def, F]; rw [Nat.add_comm]).sub tendsto_const_nhds).norm
    have hle : ‖thetaP q w - F N w‖ ≤ C * (Real.exp (q ^ (N + 1) * R / (1 - q)) - 1) :=
      le_of_tendsto hlim_d (Eventually.of_forall hdiff_M)
    rw [dist_eq_norm]
    exact hle.trans_lt hN_lt
  have hdiff_F : ∀ N : ℕ, DifferentiableOn ℂ (F N) (Metric.ball (0 : ℂ) R) := by
    intro N
    refine Differentiable.differentiableOn ?_
    dsimp only [F]
    fun_prop
  have hD := (hU.tendstoLocallyUniformlyOn).differentiableOn (Eventually.of_forall hdiff_F) Metric.isOpen_ball
  exact hD.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [Metric.mem_ball, R]))

/-! ### 3. Annulus Theta Function `thetaE q w` -/

/-- Jacobi-type annulus theta function
`E(w) = (1 - w) * ∏_{n ≥ 1} (1 - q^n w) * (1 - q^n / w)`. -/
noncomputable def thetaE (q : ℝ) (w : ℂ) : ℂ :=
  (1 - w) * thetaP q w * thetaP q w⁻¹

lemma thetaE_differentiableAt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {w : ℂ} (hw : w ≠ 0) :
    DifferentiableAt ℂ (thetaE q) w := by
  unfold thetaE
  exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).mul
    (thetaP_differentiable hq0 hq1 w) |>.mul
    ((thetaP_differentiable hq0 hq1 w⁻¹).comp w (differentiableAt_inv hw))

lemma thetaE_differentiableOn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    DifferentiableOn ℂ (thetaE q) ({0}ᶜ : Set ℂ) :=
  fun _ hw => (thetaE_differentiableAt hq0 hq1 hw).differentiableWithinAt

lemma thetaE_conj {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (w : ℂ) :
    thetaE q (conj w) = conj (thetaE q w) := by
  unfold thetaE
  rw [thetaP_conj hq0 hq1 w, ← map_inv₀, thetaP_conj hq0 hq1 w⁻¹]
  simp [map_mul, map_sub, map_one]

lemma thetaE_one (q : ℝ) : thetaE q 1 = 0 := by
  unfold thetaE; simp

lemma thetaE_inv {q : ℝ} {w : ℂ} (hw : w ≠ 0) :
    thetaE q w⁻¹ = -thetaE q w / w := by
  unfold thetaE
  rw [inv_inv]
  field_simp [hw]
  ring

lemma thetaE_mul_q {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ} (hw : w ≠ 0) :
    thetaE q ((q : ℂ) * w) = -thetaE q w / w := by
  unfold thetaE
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have h1 := thetaP_shift hq0.le hq1 w
  have h2 := thetaP_shift hq0.le hq1 (((q : ℂ) * w)⁻¹)
  rw [show (q : ℂ) * ((q : ℂ) * w)⁻¹ = w⁻¹ by field_simp [hqC, hw]] at h2
  rw [h1, h2]
  field_simp [hw]
  ring

lemma thetaE_eq_zero_iff {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ} (hw : w ≠ 0) :
    thetaE q w = 0 ↔ ∃ k : ℤ, w = (q : ℂ) ^ k := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  unfold thetaE
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, thetaP_eq_zero_iff hq0.le hq1,
    thetaP_eq_zero_iff hq0.le hq1]
  constructor
  · rintro ((h | ⟨n, hn⟩) | ⟨n, hn⟩)
    · exact ⟨0, by simpa using h.symm⟩
    · refine ⟨-(n + 1 : ℤ), ?_⟩
      have : w = ((q : ℂ) ^ (n + 1))⁻¹ := eq_inv_of_mul_eq_one_right hn
      rw [this, zpow_neg, show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    · refine ⟨(n + 1 : ℤ), ?_⟩
      have : (q : ℂ) ^ (n + 1) = w := by
        calc (q : ℂ) ^ (n + 1) = (q : ℂ) ^ (n + 1) * w⁻¹ * w := by field_simp [hw]
          _ = 1 * w := by rw [hn]
          _ = w := one_mul w
      rw [show (n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, this]
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat m =>
      cases m with
      | zero => left; left; simp
      | succ n =>
        right; refine ⟨n, ?_⟩
        rw [show Int.ofNat (n + 1) = ((n + 1 : ℕ) : ℤ) from rfl, zpow_natCast,
          mul_inv_cancel₀ (pow_ne_zero _ hqC)]
    | negSucc n =>
      left; right; refine ⟨n, ?_⟩
      rw [zpow_negSucc, mul_inv_cancel₀ (pow_ne_zero _ hqC)]

lemma thetaE_ne_zero_of_norm_mem_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hlo : q < ‖w‖) (hhi : ‖w‖ < 1) : thetaE q w ≠ 0 := by
  intro hz
  have hw : w ≠ 0 := norm_pos_iff.mp (hq0.trans hlo)
  obtain ⟨k, rfl⟩ := (thetaE_eq_zero_iff hq0 hq1 hw).mp hz
  rw [norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at hlo hhi
  by_cases hk : 0 ≤ k
  · have : q ^ k ≤ q ^ (0 : ℤ) := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hk
    by_cases hk0 : k = 0
    · subst hk0; simp at hhi
    · have hk1 : 1 ≤ k := by omega
      have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hk1
      rw [zpow_one] at this; linarith
  · have hk1 : k ≤ -1 := by omega
    have := zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hk1
    rw [zpow_neg_one] at this
    have : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
    linarith

lemma thetaE_ne_zero_of_norm_gt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {w : ℂ}
    (hlo : 1 < ‖w‖) (hhi : ‖w‖ < q⁻¹) : thetaE q w ≠ 0 := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hw : w ≠ 0 := norm_pos_iff.mp hw0
  have hinv_lo : q < ‖w⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hq0 hw0).mpr hhi
  have hinv_hi : ‖w⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hlo
  have hne := thetaE_ne_zero_of_norm_mem_Ioo hq0 hq1 hinv_lo hinv_hi
  rw [thetaE_inv hw] at hne
  intro hz; exact hne (by simp [hz])

lemma thetaE_ne_zero_of_neg_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {x : ℝ} (hx : 0 < x) :
    thetaE q (-(x : ℂ)) ≠ 0 := by
  intro hz
  have hne : (-(x : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hx.ne')
  obtain ⟨k, hk⟩ := (thetaE_eq_zero_iff hq0 hq1 hne).mp hz
  have hre := congrArg Complex.re hk
  have : ((q : ℂ) ^ k).re = q ^ k := by
    have : (q : ℂ) ^ k = ((q ^ k : ℝ) : ℂ) := by norm_cast
    rw [this]; rfl
  rw [this, Complex.neg_re, Complex.ofReal_re] at hre
  have hpos : 0 < q ^ k := zpow_pos hq0 k
  linarith

/-- Exact derivative of `thetaE q` at `w = 1`: `deriv (thetaE q) 1 = -(thetaP q 1)^2`. -/
lemma thetaE_deriv_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasDerivAt (thetaE q) (-(thetaP q 1) ^ 2) 1 := by
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => thetaP q w * thetaP q w⁻¹)
      (deriv (fun w => thetaP q w * thetaP q w⁻¹) 1) 1 :=
    ((thetaP_differentiable hq0 hq1 1).mul
      ((thetaP_differentiable hq0 hq1 (1 : ℂ)⁻¹).comp 1 (differentiableAt_inv one_ne_zero))).hasDerivAt
  have hm := h1.mul h2
  have heq : thetaE q = (fun w : ℂ => 1 - w) * (fun w : ℂ => thetaP q w * thetaP q w⁻¹) := by
    funext w; dsimp only [Pi.mul_apply]; unfold thetaE; ring
  rw [heq]
  convert hm using 1
  rw [sub_self, zero_mul, add_zero, inv_one, neg_one_mul, sq]

/-! ### 4. Positive Ratio Product `phiInf q x` and Exact Bounds (eq. (31)) -/

/-- Positive ratio product `Φ(x) = ∏_{n ≥ 0} (1 - x q^n) / (1 + x q^n)`. -/
noncomputable def phiInf (q x : ℝ) : ℝ :=
  ∏' n : ℕ, (1 - x * q ^ n) / (1 + x * q ^ n)

private lemma chi_eq_one_sub {u : ℝ} (hu : 0 ≤ u) :
    (1 - u) / (1 + u) = 1 + (-(2 * u / (1 + u))) := by
  have hpos : 0 < 1 + u := by linarith
  field_simp [hpos.ne']; ring

lemma phiInf_multipliable {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx0 : 0 ≤ x) :
    Multipliable (fun n : ℕ => (1 - x * q ^ n) / (1 + x * q ^ n)) := by
  have hs : Summable (fun n : ℕ => ‖-(2 * (x * q ^ n) / (1 + x * q ^ n))‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (2 * x))
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    have hden : 1 ≤ 1 + x * q ^ n := le_add_of_nonneg_right (by positivity)
    calc 2 * (x * q ^ n) / (1 + x * q ^ n)
        ≤ 2 * (x * q ^ n) / 1 := by gcongr
      _ = 2 * x * q ^ n := by ring
  exact (multipliable_one_add_of_summable hs).congr fun n => (chi_eq_one_sub (by positivity)).symm

lemma phiInf_tendsto_partial {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx0 : 0 ≤ x) :
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - x * q ^ n) / (1 + x * q ^ n))
      atTop (𝓝 (phiInf q x)) :=
  (phiInf_multipliable hq0 hq1 hx0).hasProd.tendsto_prod_nat

/-- Elementary lower bound `(1 - u) / (1 + u) ≥ exp(-2u / (1 - u))` for `0 ≤ u < 1`. -/
lemma chi_ge_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.exp (-(2 * u / (1 - u))) ≤ (1 - u) / (1 + u) := by
  have h1m : 0 < 1 - u := by linarith
  have h1p : 0 < 1 + u := by linarith
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
  have hlin : 1 + 2 * u / (1 - u) ≤ Real.exp (2 * u / (1 - u)) := by
    linarith [Real.add_one_le_exp (2 * u / (1 - u))]
  have heq : 1 + 2 * u / (1 - u) = (1 + u) / (1 - u) := by
    field_simp [h1m.ne']; ring
  rw [heq] at hlin
  calc (1 : ℝ) = ((1 + u) / (1 - u)) * ((1 - u) / (1 + u)) := by field_simp [h1m.ne', h1p.ne']
    _ ≤ Real.exp (2 * u / (1 - u)) * ((1 - u) / (1 + u)) := by gcongr

/-- Two-sided truncation enclosure for `phiInf q x` (Wikström 2026, eq. (31)). -/
theorem phiInf_enclosure {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (N : ℕ) :
    let P := ∏ n ∈ Finset.range N, (1 - x * q ^ n) / (1 + x * q ^ n)
    let ε := 2 * x * q ^ N / ((1 - x * q ^ N) * (1 - q))
    P * Real.exp (-ε) ≤ phiInf q x ∧ phiInf q x ≤ P := by
  intro P ε
  have hP_pos : 0 < P := Finset.prod_pos fun n _ => by
    have hxq : x * q ^ n < 1 := by
      calc x * q ^ n ≤ x * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le) hx0
        _ < 1 := by linarith
    exact div_pos (by linarith) (by linarith [mul_nonneg hx0 (pow_nonneg hq0 n)])
  have htail_le : ∀ M : ℕ,
      (∏ k ∈ Finset.range M, (1 - x * q ^ (N + k)) / (1 + x * q ^ (N + k))) ≤ 1 := fun M =>
    Finset.prod_le_one₀ (fun k _ => by
      have : x * q ^ (N + k) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le) hx0).trans (by linarith)
      exact div_nonneg (by linarith) (by linarith [mul_nonneg hx0 (pow_nonneg hq0 (N + k))]))
      (fun k _ => div_le_one_of_le₀ (by linarith [mul_nonneg hx0 (pow_nonneg hq0 (N + k))])
        (by linarith [mul_nonneg hx0 (pow_nonneg hq0 (N + k))]))
  have hxqN_lt : x * q ^ N < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le) hx0).trans_lt (by linarith)
  have htail_ge : ∀ M : ℕ,
      Real.exp (-ε) ≤ ∏ k ∈ Finset.range M, (1 - x * q ^ (N + k)) / (1 + x * q ^ (N + k)) := by
    intro M
    have hsum : ∑ k ∈ Finset.range M, 2 * (x * q ^ (N + k)) / (1 - x * q ^ (N + k)) ≤ ε := by
      have h1 : ∑ k ∈ Finset.range M, 2 * (x * q ^ (N + k)) / (1 - x * q ^ (N + k)) ≤
          ∑ k ∈ Finset.range M, (2 * x * q ^ N / (1 - x * q ^ N)) * q ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hqle : q ^ (N + k) ≤ q ^ N := by
          rw [pow_add]; exact mul_le_of_le_one_right (pow_nonneg hq0 N) (pow_le_one₀ hq0 hq1.le)
        have hden : 1 - x * q ^ N ≤ 1 - x * q ^ (N + k) := by nlinarith
        have hnum : 2 * (x * q ^ (N + k)) = (2 * x * q ^ N) * q ^ k := by rw [pow_add]; ring
        rw [hnum]
        calc (2 * x * q ^ N) * q ^ k / (1 - x * q ^ (N + k))
            ≤ (2 * x * q ^ N) * q ^ k / (1 - x * q ^ N) := by
              gcongr
          _ = (2 * x * q ^ N / (1 - x * q ^ N)) * q ^ k := by ring
      calc ∑ k ∈ Finset.range M, 2 * (x * q ^ (N + k)) / (1 - x * q ^ (N + k))
          ≤ ∑ k ∈ Finset.range M, (2 * x * q ^ N / (1 - x * q ^ N)) * q ^ k := h1
        _ ≤ ∑' k : ℕ, (2 * x * q ^ N / (1 - x * q ^ N)) * q ^ k :=
            ((summable_geometric_of_lt_one hq0 hq1).mul_left _).sum_le_tsum _ fun _ _ => by
              have : 0 < 1 - x * q ^ N := by linarith
              positivity
        _ = (2 * x * q ^ N / (1 - x * q ^ N)) * (1 - q)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        _ = ε := by
            dsimp only [ε]
            rw [div_mul_eq_div_mul_one_div, one_div]
    calc Real.exp (-ε)
        ≤ Real.exp (-(∑ k ∈ Finset.range M, 2 * (x * q ^ (N + k)) / (1 - x * q ^ (N + k)))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = ∏ k ∈ Finset.range M, Real.exp (-(2 * (x * q ^ (N + k)) / (1 - x * q ^ (N + k)))) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ k ∈ Finset.range M, (1 - x * q ^ (N + k)) / (1 + x * q ^ (N + k)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun k _ => ?_
          have hlt : x * q ^ (N + k) < 1 :=
            (mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1.le) hx0).trans_lt (by linarith)
          exact chi_ge_exp_neg (by positivity) hlt
  have hlim : Tendsto (fun M : ℕ =>
      ∏ n ∈ Finset.range (N + M), (1 - x * q ^ n) / (1 + x * q ^ n)) atTop (𝓝 (phiInf q x)) :=
    ((phiInf_tendsto_partial hq0 hq1 hx0).comp (tendsto_add_atTop_nat N)).congr fun M => by
      dsimp only [Function.comp_def]; rw [Nat.add_comm]
  constructor
  · refine ge_of_tendsto hlim (Eventually.of_forall fun M => ?_)
    rw [Finset.prod_range_add]
    exact mul_le_mul_of_nonneg_left (htail_ge M) hP_pos.le
  · refine le_of_tendsto hlim (Eventually.of_forall fun M => ?_)
    rw [Finset.prod_range_add]
    exact mul_le_of_le_one_right hP_pos.le (htail_le M)

lemma phiInf_pos {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < phiInf q x := by
  have h := (phiInf_enclosure hq0 hq1 hx0 hx1 0).1
  rw [Finset.prod_range_zero, one_mul] at h
  exact (Real.exp_pos _).trans_le h

/-- Relation between `thetaP` at real arguments and `phiInf`. -/
lemma thetaP_real_div_neg {q x : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hx0 : 0 ≤ x) :
    thetaP q (x : ℂ) / thetaP q (-(x : ℂ)) = (phiInf q (x * q) : ℂ) := by
  have hpos_den : thetaP q (-(x : ℂ)) ≠ 0 :=
    thetaP_ne_zero hq0 hq1 fun n => by
      intro heq
      have hre := congrArg Complex.re heq
      have : ((q : ℂ) ^ (n + 1) * -(x : ℂ)).re = -(q ^ (n + 1) * x) := by
        have h : (q : ℂ) ^ (n + 1) * -(x : ℂ) = ((-(q ^ (n + 1) * x) : ℝ) : ℂ) := by
          push_cast; ring
        rw [h]; rfl
      rw [this, Complex.one_re] at hre
      nlinarith [pow_nonneg hq0 (n + 1)]
  have hlimL := (thetaP_tendsto_partial hq0 hq1 (x : ℂ)).div
    (thetaP_tendsto_partial hq0 hq1 (-(x : ℂ))) hpos_den
  have hlimR := (Complex.continuous_ofReal.tendsto (phiInf q (x * q))).comp
    (phiInf_tendsto_partial hq0 hq1 (mul_nonneg hx0 hq0))
  refine tendsto_nhds_unique hlimL (hlimR.congr fun N => ?_)
  dsimp only [Function.comp_def, Pi.div_apply]
  rw [Complex.ofReal_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  push_cast; congr 1 <;> ring

/-- Exact identity `thetaE q t / thetaE q (-t) = ((1 - t)/(1 + t)) * Φ(qt) * Φ(q/t)` (eq. (20)). -/
lemma thetaE_real_ratio {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht_lo : q < t) (_ht_hi : t < 1) :
    thetaE q (t : ℂ) / thetaE q (-(t : ℂ)) =
      (((1 - t) / (1 + t) * phiInf q (q * t) * phiInf q (q / t) : ℝ) : ℂ) := by
  have ht0 : 0 < t := hq0.trans ht_lo
  have h1 := thetaP_real_div_neg hq0.le hq1 ht0.le
  have h2 := thetaP_real_div_neg hq0.le hq1 (inv_nonneg.mpr ht0.le)
  unfold thetaE
  rw [show (-(t : ℂ))⁻¹ = -((t⁻¹ : ℝ) : ℂ) by push_cast; ring,
    show (t : ℂ)⁻¹ = ((t⁻¹ : ℝ) : ℂ) by push_cast; ring]
  have h1p : (1 : ℂ) - -(t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
  have h1m : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
  have hdiv : ((1 : ℂ) - t) * thetaP q t * thetaP q ((t⁻¹ : ℝ) : ℂ) /
        (((1 : ℂ) - -t) * thetaP q (-t) * thetaP q (-((t⁻¹ : ℝ) : ℂ))) =
      (((1 : ℂ) - t) / ((1 : ℂ) - -t)) * (thetaP q t / thetaP q (-t)) *
        (thetaP q ((t⁻¹ : ℝ) : ℂ) / thetaP q (-((t⁻¹ : ℝ) : ℂ))) := by
    rw [div_mul_div_comm, div_mul_div_comm]
  rw [hdiv, h1m, h1p, h1, h2]
  rw [mul_comm t q, show t⁻¹ * q = q / t by rw [div_eq_mul_inv, mul_comm]]
  push_cast; ring

/-- Exact identity `thetaE q c / thetaE q (-c) = (phiInf q c)^2` (eq. (14)). -/
lemma thetaE_kappa_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    let q := c ^ 2
    thetaE q (c : ℂ) / thetaE q (-(c : ℂ)) = ((phiInf q c ^ 2 : ℝ) : ℂ) := by
  intro q
  have hq0 : 0 < q := sq_pos_of_pos hc0
  have hq1 : q < 1 := by nlinarith
  have hlo : q < c := by dsimp only [q]; nlinarith
  have h := thetaE_real_ratio hq0 hq1 hlo hc1
  rw [h]
  congr 1
  have hq_div : q / c = c := by dsimp only [q]; field_simp [hc0.ne']
  rw [hq_div]
  have hshift : ((1 - c) / (1 + c)) * phiInf q (q * c) = phiInf q c := by
    have h1 := ((continuous_const_mul ((1 - c) / (1 + c))).tendsto (phiInf q (q * c))).comp
      (phiInf_tendsto_partial hq0.le hq1 (mul_nonneg hq0.le hc0.le))
    have h2 : Tendsto (fun N : ℕ =>
        ∏ n ∈ Finset.range (N + 1), (1 - c * q ^ n) / (1 + c * q ^ n)) atTop (𝓝 (phiInf q c)) :=
      (phiInf_tendsto_partial hq0.le hq1 hc0.le).comp (tendsto_add_atTop_nat 1)
    have heq : (fun N : ℕ => ∏ n ∈ Finset.range (N + 1), (1 - c * q ^ n) / (1 + c * q ^ n)) =
        fun N : ℕ => ((1 - c) / (1 + c)) *
          ∏ n ∈ Finset.range N, (1 - q * c * q ^ n) / (1 + q * c * q ^ n) := by
      ext N
      rw [Finset.prod_range_succ']
      simp only [pow_zero, mul_one, mul_comm _ ((1 - c) / (1 + c))]
      congr 1
      refine Finset.prod_congr rfl fun n _ => ?_
      congr 1 <;> ring
    rw [heq] at h2
    exact (tendsto_nhds_unique h2 h1).symm
  calc (1 - c) / (1 + c) * phiInf q (q * c) * phiInf q c
      = phiInf q c * phiInf q c := by rw [hshift]
    _ = phiInf q c ^ 2 := by ring

end Korenblum68a
