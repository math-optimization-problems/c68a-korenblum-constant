module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hybrid Moment-Duality Criterion (Wikström 2026, Theorem 5.1)

Formalization of the finite-atom plus `[R, 1]` Lebesgue-tail moment
criterion for Korenblum admissibility. Generic in the circle contraction factor `β`.
-/

open scoped BigOperators
open MeasureTheory Filter Topology

@[expose] public section

namespace Korenblum68a

/-- Annular Hardy kernel weight `h_s(k) = (1 + s) q^k / (q^k + s)`. -/
noncomputable def kernelWeight (q s : ℝ) (k : ℕ) : ℝ :=
  (1 + s) * q ^ k / (q ^ k + s)

lemma kernelWeight_nonneg {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (k : ℕ) :
    0 ≤ kernelWeight q s k := by
  unfold kernelWeight
  positivity

lemma kernelWeight_le_one_add_div {q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (k : ℕ) :
    kernelWeight q s k ≤ (1 + s) / s * q ^ k := by
  unfold kernelWeight
  have hden : s ≤ q ^ k + s := le_add_of_nonneg_left (pow_nonneg hq k)
  calc (1 + s) * q ^ k / (q ^ k + s)
      ≤ (1 + s) * q ^ k / s := by gcongr
    _ = (1 + s) / s * q ^ k := by ring

/-- Finite-atom + `[R, 1]` Lebesgue-tail certificate structure (generic in `β`). -/
structure HybridCert where
  c : ℝ
  hc0 : 0 < c
  hc1 : c < 1
  R : ℝ
  hRq : c ^ 2 ≤ R
  hR1 : R < 1
  nRad : ℕ
  tRad : Fin nRad → ℝ
  wRad : Fin nRad → ℝ
  htRad : ∀ i, c ^ 2 ≤ tRad i ∧ tRad i ≤ R
  hwRad : ∀ i, 0 ≤ wRad i
  nKern : ℕ
  sKern : Fin nKern → ℝ
  vKern : Fin nKern → ℝ
  hsKern : ∀ j, 0 < sKern j
  hvKern : ∀ j, 0 ≤ vKern j
  γR : ℝ
  hγR : 0 ≤ γR

/-- Kernel transform `ν̂(k) = ∑_j v_j h_{s_j}(k)`. -/
noncomputable def HybridCert.nuHat (C : HybridCert) (k : ℕ) : ℝ :=
  ∑ j : Fin C.nKern, C.vKern j * kernelWeight (C.c ^ 2) (C.sKern j) k

/-- Residual tail `τ_k = R^{k+1} / (k + 1)`. -/
noncomputable def HybridCert.tau (C : HybridCert) (k : ℕ) : ℝ :=
  C.R ^ (k + 1) / ((k : ℝ) + 1)

/-- Elementary lower bound on `J_k = ∫_R^1 (1 - β(t)) t^k dt`:
`γ_R * (1 - R^{k+1}((k + 2) - (k + 1) R)) / ((k + 1)(k + 2))`. -/
noncomputable def HybridCert.JLower (C : HybridCert) (k : ℕ) : ℝ :=
  C.γR * (1 - C.R ^ (k + 1) * (((k : ℝ) + 2) - ((k : ℝ) + 1) * C.R)) /
    (((k : ℝ) + 1) * ((k : ℝ) + 2))

lemma HybridCert.nuHat_nonneg (C : HybridCert) (k : ℕ) : 0 ≤ C.nuHat k := by
  unfold HybridCert.nuHat
  exact Finset.sum_nonneg fun j _ =>
    mul_nonneg (C.hvKern j) (kernelWeight_nonneg (sq_nonneg C.c) (C.hsKern j) k)

lemma tail_moment_diff (R : ℝ) (k : ℕ) :
    (1 - R ^ (k + 1)) / ((k : ℝ) + 1) - (1 - R ^ (k + 2)) / ((k : ℝ) + 2) =
      (1 - R ^ (k + 1) * (((k : ℝ) + 2) - ((k : ℝ) + 1) * R)) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

lemma HybridCert.JLower_eq (C : HybridCert) (k : ℕ) :
    C.JLower k =
      C.γR * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - (1 - C.R ^ (k + 2)) / ((k : ℝ) + 2)) := by
  unfold HybridCert.JLower
  rw [tail_moment_diff C.R k]
  ring

lemma integral_one_sub_mul_pow (R b : ℝ) (k : ℕ) :
    ∫ t in R..b, (1 - t) * t ^ k =
      (b ^ (k + 1) - R ^ (k + 1)) / ((k : ℝ) + 1) -
      (b ^ (k + 2) - R ^ (k + 2)) / ((k : ℝ) + 2) := by
  have hsub : (fun t : ℝ => (1 - t) * t ^ k) = (fun t : ℝ => t ^ k - t ^ (k + 1)) := by
    ext t; ring
  rw [hsub, intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable R b)
      ((continuous_pow (k + 1)).intervalIntegrable R b), integral_pow, integral_pow]
  norm_cast

lemma integral_weight_pow (R b γ : ℝ) (k : ℕ) :
    ∫ t in R..b, (1 - γ * (1 - t)) * t ^ k =
      (b ^ (k + 1) - R ^ (k + 1)) / ((k : ℝ) + 1) -
      γ * ((b ^ (k + 1) - R ^ (k + 1)) / ((k : ℝ) + 1) -
           (b ^ (k + 2) - R ^ (k + 2)) / ((k : ℝ) + 2)) := by
  have hsub : (fun t : ℝ => (1 - γ * (1 - t)) * t ^ k) =
      (fun t : ℝ => t ^ k - γ * ((1 - t) * t ^ k)) := by
    ext t; ring
  have hc2 : Continuous (fun t : ℝ => γ * ((1 - t) * t ^ k)) :=
    continuous_const.mul ((continuous_const.sub continuous_id).mul (continuous_pow k))
  rw [hsub, intervalIntegral.integral_sub ((continuous_pow k).intervalIntegrable R b)
      (hc2.intervalIntegrable R b),
      intervalIntegral.integral_const_mul, integral_pow, integral_one_sub_mul_pow]

lemma integral_weight_pow_le_at_one {R b γ : ℝ} (hR0 : 0 ≤ R) (hRb : R ≤ b) (hb1 : b ≤ 1)
    (hγ1 : ∀ t, R ≤ t → t ≤ 1 → 0 ≤ 1 - γ * (1 - t)) (k : ℕ) :
    (∫ t in R..b, (1 - γ * (1 - t)) * t ^ k) ≤
      (1 - R ^ (k + 1)) / ((k : ℝ) + 1) -
      γ * ((1 - R ^ (k + 1)) / ((k : ℝ) + 1) - (1 - R ^ (k + 2)) / ((k : ℝ) + 2)) := by
  have hcont : Continuous (fun t : ℝ => (1 - γ * (1 - t)) * t ^ k) :=
    (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).mul (continuous_pow k)
  have h1 : (∫ t in R..1, (1 - γ * (1 - t)) * t ^ k) =
      (1 - R ^ (k + 1)) / ((k : ℝ) + 1) -
      γ * ((1 - R ^ (k + 1)) / ((k : ℝ) + 1) - (1 - R ^ (k + 2)) / ((k : ℝ) + 2)) := by
    rw [integral_weight_pow]; simp
  rw [← h1]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable R b) (hcont.intervalIntegrable b 1)
  rw [← hsplit]
  have hnn : 0 ≤ ∫ t in b..1, (1 - γ * (1 - t)) * t ^ k := by
    apply intervalIntegral.integral_nonneg hb1
    intro t ht
    exact mul_nonneg (hγ1 t (hRb.trans ht.1) ht.2) (pow_nonneg (hR0.trans (hRb.trans ht.1)) k)
  linarith

lemma integral_finset_sum_interval {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b := by
      have h := IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
      convert h using 1; ext t; simp
    have hfun : (fun t => ∑ j ∈ insert i s, f j t) = fun t => f i t + ∑ j ∈ s, f j t := by
      ext t; exact Finset.sum_insert hi
    rw [hfun, intervalIntegral.integral_add hfi hfs, Finset.sum_insert hi,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Core hybrid moment-duality theorem (Wikström 2026, Theorem 5.1, zero-`sorry` direct proof). -/
theorem hybrid_moment_duality
    (C : HybridCert)
    (β : ℝ → ℝ)
    (hβ_nonneg : ∀ t, C.c ^ 2 ≤ t → t < 1 → 0 ≤ β t)
    (hβ_tail : ∀ t, C.R ≤ t → t < 1 → C.γR * (1 - t) ≤ 1 - β t)
    (x y : ℕ → ℝ)
    (hx_nn : ∀ k, 0 ≤ x k)
    (hy_nn : ∀ k, 0 ≤ y k)
    (hx_sum : Summable (fun k => x k / ((k : ℝ) + 1)))
    (hy_sum : Summable (fun k => y k / ((k : ℝ) + 1)))
    (hx_rad_sum : ∀ t, 0 ≤ t → t < 1 → Summable (fun k => x k * t ^ k))
    (hy_rad_sum : ∀ t, 0 ≤ t → t < 1 → Summable (fun k => y k * t ^ k))
    (hcircle : ∀ t, C.c ^ 2 ≤ t → t < 1 →
      (∑' k, x k * t ^ k) ≤ β t * (∑' k, y k * t ^ k))
    (hkernel : ∀ s, 0 < s →
      (∑' k, x k * kernelWeight (C.c ^ 2) s k) ≤
      (∑' k, y k * kernelWeight (C.c ^ 2) s k))
    (hA : ∀ k : ℕ, C.tau k ≤ (∑ i : Fin C.nRad, C.wRad i * (C.tRad i) ^ k) + C.nuHat k)
    (hB : ∀ k : ℕ, (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (C.tRad i) ^ k) + C.nuHat k
        ≤ C.JLower k + C.tau k) :
    (∑' k, x k / ((k : ℝ) + 1)) ≤ (∑' k, y k / ((k : ℝ) + 1)) := by
  have hR0 : 0 ≤ C.R := le_trans (sq_nonneg C.c) C.hRq
  have hq0 : 0 ≤ C.c ^ 2 := sq_nonneg C.c
  have hq1 : C.c ^ 2 < 1 := lt_of_le_of_lt C.hRq C.hR1
  have hγ_bound : ∀ t, C.R ≤ t → t ≤ 1 → 0 ≤ 1 - C.γR * (1 - t) := by
    intro t hRt ht1
    rcases lt_or_eq_of_le ht1 with hlt | rfl
    · have h1 := hβ_nonneg t (C.hRq.trans hRt) hlt
      have h2 := hβ_tail t hRt hlt
      linarith
    · simp
  have hx_kern_sum : ∀ j : Fin C.nKern, Summable (fun k => x k * kernelWeight (C.c ^ 2) (C.sKern j) k) := by
    intro j
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hx_nn k) (kernelWeight_nonneg hq0 (C.hsKern j) k))
      (fun k => mul_le_mul_of_nonneg_left (kernelWeight_le_one_add_div hq0 (C.hsKern j) k) (hx_nn k))
      ?_
    have := (hx_rad_sum (C.c ^ 2) hq0 hq1).mul_left ((1 + C.sKern j) / C.sKern j)
    exact this.congr fun k => by ring
  have hy_kern_sum : ∀ j : Fin C.nKern, Summable (fun k => y k * kernelWeight (C.c ^ 2) (C.sKern j) k) := by
    intro j
    refine Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hy_nn k) (kernelWeight_nonneg hq0 (C.hsKern j) k))
      (fun k => mul_le_mul_of_nonneg_left (kernelWeight_le_one_add_div hq0 (C.hsKern j) k) (hy_nn k))
      ?_
    have := (hy_rad_sum (C.c ^ 2) hq0 hq1).mul_left ((1 + C.sKern j) / C.sKern j)
    exact this.congr fun k => by ring
  have hWy_nn : ∀ k : ℕ, 0 ≤ (1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k := by
    intro k
    have h1 := integral_weight_pow_le_at_one hR0 le_rfl C.hR1.le hγ_bound k
    rw [intervalIntegral.integral_same] at h1
    rw [C.JLower_eq k]
    exact h1
  have hJL_nn : ∀ k : ℕ, 0 ≤ C.JLower k := by
    intro k
    have hJL : C.JLower k = C.γR * ∫ t in C.R..1, (1 - t) * t ^ k := by
      rw [C.JLower_eq k, integral_one_sub_mul_pow]; simp
    rw [hJL]
    refine mul_nonneg C.hγR ?_
    apply intervalIntegral.integral_nonneg C.hR1.le
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg (hR0.trans ht.1) k)
  have hWy_le : ∀ k : ℕ, (1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have h1 : 0 ≤ C.R ^ (k + 1) / ((k : ℝ) + 1) := by positivity
    have h2 := hJL_nn k
    have h3 : (1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) - C.R ^ (k + 1) / ((k : ℝ) + 1) := by ring
    linarith
  have hy_tail_sum : Summable (fun k => y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k)) :=
    Summable.of_nonneg_of_le
      (fun k => mul_nonneg (hy_nn k) (hWy_nn k))
      (fun k => by
        calc y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k)
            ≤ y k * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hWy_le k) (hy_nn k)
          _ = y k / ((k : ℝ) + 1) := by ring)
      hy_sum
  refine hx_sum.tsum_le_of_sum_le fun s => ?_
  have htail_s :
      (∑ k ∈ s, x k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1))) ≤
      (∑' k, y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k)) := by
    have hle_b : ∀ b, C.R < b → b < 1 →
        (∑ k ∈ s, x k * ((b ^ (k + 1) - C.R ^ (k + 1)) / ((k : ℝ) + 1))) ≤
        (∑' k, y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k)) := by
      intro b hRb hb1
      have h_lhs : (∑ k ∈ s, x k * ((b ^ (k + 1) - C.R ^ (k + 1)) / ((k : ℝ) + 1))) =
          ∫ t in C.R..b, (∑ k ∈ s, x k * t ^ k) := by
        rw [integral_finset_sum_interval]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [intervalIntegral.integral_const_mul, integral_pow]
        · intro k _
          exact (continuous_const.mul (continuous_pow k)).intervalIntegrable C.R b
      rw [h_lhs]
      -- Use `intervalIntegral.integral_of_le hRb.le` and `MeasureTheory.integral_tsum`!
      let g : ℕ → ℝ → ℝ := fun k t => y k * ((1 - C.γR * (1 - t)) * t ^ k)
      have hg_cont : ∀ k, Continuous (g k) := fun k =>
        continuous_const.mul ((continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))).mul (continuous_pow k))
      have hg_bound : ∀ k, ∀ t ∈ Set.Icc C.R b, ‖g k t‖ ≤ y k * b ^ k := by
        intro k t ht
        have h1 : 0 ≤ 1 - C.γR * (1 - t) := hγ_bound t ht.1 (ht.2.trans hb1.le)
        have h2 : 1 - C.γR * (1 - t) ≤ 1 := by
          have : 0 ≤ C.γR * (1 - t) := mul_nonneg C.hγR (sub_nonneg.mpr (ht.2.trans hb1.le))
          linarith
        have h3 : 0 ≤ t ^ k := pow_nonneg (hR0.trans ht.1) k
        have hnn : 0 ≤ g k t := mul_nonneg (hy_nn k) (mul_nonneg h1 h3)
        rw [Real.norm_of_nonneg hnn]
        calc y k * ((1 - C.γR * (1 - t)) * t ^ k)
            ≤ y k * (1 * b ^ k) := by
              gcongr
              · exact hy_nn k
              · exact hR0.trans ht.1
              · exact ht.2
          _ = y k * b ^ k := by ring
      have h_series_int :
          (∫ t in C.R..b, ∑' k, g k t) = ∑' k, ∫ t in C.R..b, g k t := by
        simp_rw [intervalIntegral.integral_of_le hRb.le]
        refine MeasureTheory.integral_tsum (fun k => (hg_cont k).aestronglyMeasurable) ?_
        -- Show `∑' k, ∫⁻ t in Ioc C.R b, ‖g k t‖ₑ ≠ ⊤` using majorant `y k * b ^ k`!
        have hle_enn : ∀ k, (∫⁻ t in Set.Ioc C.R b, ‖g k t‖ₑ) ≤
            ENNReal.ofReal (b - C.R) * ENNReal.ofReal (y k * b ^ k) := by
          intro k
          calc ∫⁻ t in Set.Ioc C.R b, ‖g k t‖ₑ
              ≤ ∫⁻ _t in Set.Ioc C.R b, ENNReal.ofReal (y k * b ^ k) := by
                refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hg_bound k t ⟨ht.1.le, ht.2⟩)
            _ = ENNReal.ofReal (y k * b ^ k) * volume (Set.Ioc C.R b) := by
                rw [setLIntegral_const]
            _ = ENNReal.ofReal (b - C.R) * ENNReal.ofReal (y k * b ^ k) := by
                rw [Real.volume_Ioc, mul_comm]
        have hsum_ne : (∑' k, ENNReal.ofReal (b - C.R) * ENNReal.ofReal (y k * b ^ k)) ≠ ⊤ := by
          rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
            (fun k => mul_nonneg (hy_nn k) (pow_nonneg (hR0.trans hRb.le) k))
            (hy_rad_sum b (hR0.trans hRb.le) hb1)]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
        exact ne_top_of_le_ne_top hsum_ne (tsum_le_tsum hle_enn)
      have h_tsum_int : IntervalIntegrable (fun t => ∑' k, g k t) volume C.R b := by
        have h_unif : TendstoUniformlyOn (fun (s' : Finset ℕ) t => ∑ k ∈ s', g k t)
            (fun t => ∑' k, g k t) atTop (Set.uIcc C.R b) := by
          rw [Set.uIcc_of_le hRb.le]
          exact tendstoUniformlyOn_tsum (hy_rad_sum b (hR0.trans hRb.le) hb1) fun k t ht =>
            hg_bound k t ht
        have hcont : ContinuousOn (fun t => ∑' k, g k t) (Set.uIcc C.R b) :=
          h_unif.continuousOn (Frequently.of_forall fun s' =>
            (by fun_prop : Continuous fun t => ∑ k ∈ s', g k t).continuousOn)
        exact hcont.intervalIntegrable
      have h_int_le :
          (∫ t in C.R..b, ∑ k ∈ s, x k * t ^ k) ≤ ∫ t in C.R..b, ∑' k, g k t := by
        apply intervalIntegral.integral_mono_on hRb.le
          ((by fun_prop : Continuous fun t => ∑ k ∈ s, x k * t ^ k).intervalIntegrable C.R b)
          h_tsum_int
        intro t ht
        have ht1 : t < 1 := lt_of_le_of_lt ht.2 hb1
        have ht0 : 0 ≤ t := hR0.trans ht.1
        calc ∑ k ∈ s, x k * t ^ k
            ≤ ∑' k, x k * t ^ k :=
              (hx_rad_sum t ht0 ht1).sum_le_tsum s (fun k _ => mul_nonneg (hx_nn k) (pow_nonneg ht0 k))
          _ ≤ β t * ∑' k, y k * t ^ k := hcircle t (C.hRq.trans ht.1) ht1
          _ ≤ (1 - C.γR * (1 - t)) * ∑' k, y k * t ^ k := by
              have hyt_nn : 0 ≤ ∑' k, y k * t ^ k := tsum_nonneg fun k => mul_nonneg (hy_nn k) (pow_nonneg ht0 k)
              have hbt := hβ_tail t ht.1 ht1
              nlinarith
          _ = ∑' k, (1 - C.γR * (1 - t)) * (y k * t ^ k) := tsum_mul_left.symm
          _ = ∑' k, g k t := by
              congr 1; ext k; dsimp only [g]; ring
      rw [h_series_int] at h_int_le
      refine h_int_le.trans ?_
      have h_lhs_sum : Summable (fun k => ∫ t in C.R..b, g k t) := by
        refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hy_tail_sum
        · dsimp only [g]; rw [intervalIntegral.integral_const_mul]
          refine mul_nonneg (hy_nn k) ?_
          apply intervalIntegral.integral_nonneg hRb.le
          intro t ht
          exact mul_nonneg (hγ_bound t ht.1 (ht.2.trans hb1.le)) (pow_nonneg (hR0.trans ht.1) k)
        · dsimp only [g]; rw [intervalIntegral.integral_const_mul]
          refine mul_le_mul_of_nonneg_left ?_ (hy_nn k)
          rw [C.JLower_eq k]
          exact integral_weight_pow_le_at_one hR0 hRb.le hb1.le hγ_bound k
      refine Summable.tsum_le_tsum (fun k => ?_) h_lhs_sum hy_tail_sum
      dsimp only [g]; rw [intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hy_nn k)
      rw [C.JLower_eq k]
      exact integral_weight_pow_le_at_one hR0 hRb.le hb1.le hγ_bound k
    have hcont_s : Continuous (fun b : ℝ => ∑ k ∈ s, x k * ((b ^ (k + 1) - C.R ^ (k + 1)) / ((k : ℝ) + 1))) := by
      fun_prop
    have hlim : Tendsto (fun b : ℝ => ∑ k ∈ s, x k * ((b ^ (k + 1) - C.R ^ (k + 1)) / ((k : ℝ) + 1)))
        (𝓝[<] 1) (𝓝 (∑ k ∈ s, x k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1)))) := by
      simpa using (hcont_s.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    have hev : ∀ᶠ b in 𝓝[<] 1,
        (∑ k ∈ s, x k * ((b ^ (k + 1) - C.R ^ (k + 1)) / ((k : ℝ) + 1))) ≤
        (∑' k, y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k)) := by
      have hmem : Set.Ioo C.R 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT C.hR1
      filter_upwards [hmem] with b hb
      exact hle_b b hb.1 hb.2
    exact le_of_tendsto hlim hev
  have hrad_s : ∀ i : Fin C.nRad,
      C.wRad i * (∑ k ∈ s, x k * (C.tRad i) ^ k) ≤
      C.wRad i * β (C.tRad i) * (∑' k, y k * (C.tRad i) ^ k) := by
    intro i
    have ht0 : 0 ≤ C.tRad i := hq0.trans (C.htRad i).1
    have ht1 : C.tRad i < 1 := lt_of_le_of_lt (C.htRad i).2 C.hR1
    calc C.wRad i * (∑ k ∈ s, x k * (C.tRad i) ^ k)
        ≤ C.wRad i * (∑' k, x k * (C.tRad i) ^ k) :=
          mul_le_mul_of_nonneg_left
            ((hx_rad_sum (C.tRad i) ht0 ht1).sum_le_tsum s fun k _ => mul_nonneg (hx_nn k) (pow_nonneg ht0 k))
            (C.hwRad i)
      _ ≤ C.wRad i * (β (C.tRad i) * (∑' k, y k * (C.tRad i) ^ k)) :=
          mul_le_mul_of_nonneg_left (hcircle (C.tRad i) (C.htRad i).1 ht1) (C.hwRad i)
      _ = C.wRad i * β (C.tRad i) * (∑' k, y k * (C.tRad i) ^ k) := by ring
  have hkern_s : ∀ j : Fin C.nKern,
      C.vKern j * (∑ k ∈ s, x k * kernelWeight (C.c ^ 2) (C.sKern j) k) ≤
      C.vKern j * (∑' k, y k * kernelWeight (C.c ^ 2) (C.sKern j) k) := by
    intro j
    calc C.vKern j * (∑ k ∈ s, x k * kernelWeight (C.c ^ 2) (C.sKern j) k)
        ≤ C.vKern j * (∑' k, x k * kernelWeight (C.c ^ 2) (C.sKern j) k) :=
          mul_le_mul_of_nonneg_left
            ((hx_kern_sum j).sum_le_tsum s fun k _ => mul_nonneg (hx_nn k) (kernelWeight_nonneg hq0 (C.hsKern j) k))
            (C.hvKern j)
      _ ≤ C.vKern j * (∑' k, y k * kernelWeight (C.c ^ 2) (C.sKern j) k) :=
          mul_le_mul_of_nonneg_left (hkernel (C.sKern j) (C.hsKern j)) (C.hvKern j)
  have hstep_A :
      (∑ k ∈ s, x k / ((k : ℝ) + 1)) ≤
      (∑ k ∈ s, x k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1))) +
      (∑ i : Fin C.nRad, C.wRad i * (∑ k ∈ s, x k * (C.tRad i) ^ k)) +
      (∑ j : Fin C.nKern, C.vKern j * (∑ k ∈ s, x k * kernelWeight (C.c ^ 2) (C.sKern j) k)) := by
    have hswap1 : (∑ i : Fin C.nRad, C.wRad i * (∑ k ∈ s, x k * (C.tRad i) ^ k)) =
        ∑ k ∈ s, x k * (∑ i : Fin C.nRad, C.wRad i * (C.tRad i) ^ k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    have hswap2 : (∑ j : Fin C.nKern, C.vKern j * (∑ k ∈ s, x k * kernelWeight (C.c ^ 2) (C.sKern j) k)) =
        ∑ k ∈ s, x k * C.nuHat k := by
      unfold HybridCert.nuHat
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hswap1, hswap2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hAk := hA k
    have hsplit : 1 / ((k : ℝ) + 1) = (1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) + C.tau k := by
      unfold HybridCert.tau; ring
    calc x k / ((k : ℝ) + 1)
        = x k * (1 / ((k : ℝ) + 1)) := by ring
      _ = x k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) + C.tau k) := by rw [hsplit]
      _ ≤ x k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) +
            ((∑ i : Fin C.nRad, C.wRad i * (C.tRad i) ^ k) + C.nuHat k)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hx_nn k)
      _ = x k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1)) +
          x k * (∑ i : Fin C.nRad, C.wRad i * (C.tRad i) ^ k) +
          x k * C.nuHat k := by ring
  have hstep_mid :
      (∑ k ∈ s, x k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1))) +
      (∑ i : Fin C.nRad, C.wRad i * (∑ k ∈ s, x k * (C.tRad i) ^ k)) +
      (∑ j : Fin C.nKern, C.vKern j * (∑ k ∈ s, x k * kernelWeight (C.c ^ 2) (C.sKern j) k)) ≤
      (∑' k, y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k)) +
      (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (∑' k, y k * (C.tRad i) ^ k)) +
      (∑ j : Fin C.nKern, C.vKern j * (∑' k, y k * kernelWeight (C.c ^ 2) (C.sKern j) k)) :=
    add_le_add (add_le_add htail_s (Finset.sum_le_sum fun i _ => hrad_s i))
      (Finset.sum_le_sum fun j _ => hkern_s j)
  have hy_rad_w_sum : ∀ i : Fin C.nRad,
      Summable (fun k => C.wRad i * β (C.tRad i) * (y k * (C.tRad i) ^ k)) := fun i =>
    (hy_rad_sum (C.tRad i) (hq0.trans (C.htRad i).1) (lt_of_le_of_lt (C.htRad i).2 C.hR1)).mul_left _
  have hy_kern_v_sum : ∀ j : Fin C.nKern,
      Summable (fun k => C.vKern j * (y k * kernelWeight (C.c ^ 2) (C.sKern j) k)) := fun j =>
    (hy_kern_sum j).mul_left _
  have hsum_rad_eq :
      (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (∑' k, y k * (C.tRad i) ^ k)) =
      ∑' k, y k * (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (C.tRad i) ^ k) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ => hy_rad_w_sum i]
    congr 1; ext k
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_kern_eq :
      (∑ j : Fin C.nKern, C.vKern j * (∑' k, y k * kernelWeight (C.c ^ 2) (C.sKern j) k)) =
      ∑' k, y k * C.nuHat k := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun j _ => hy_kern_v_sum j]
    congr 1; ext k
    unfold HybridCert.nuHat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hy_rad_tot_sum : Summable (fun k => y k * (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (C.tRad i) ^ k)) := by
    have := summable_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hy_rad_w_sum i)
    refine this.congr fun k => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hy_kern_tot_sum : Summable (fun k => y k * C.nuHat k) := by
    have := summable_sum (s := Finset.univ) (fun j (_ : j ∈ Finset.univ) => hy_kern_v_sum j)
    refine this.congr fun k => ?_
    unfold HybridCert.nuHat
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hstep_B :
      (∑' k, y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k)) +
      (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (∑' k, y k * (C.tRad i) ^ k)) +
      (∑ j : Fin C.nKern, C.vKern j * (∑' k, y k * kernelWeight (C.c ^ 2) (C.sKern j) k)) ≤
      ∑' k, y k / ((k : ℝ) + 1) := by
    rw [hsum_rad_eq, hsum_kern_eq, ← hy_tail_sum.tsum_add hy_rad_tot_sum,
        ← (hy_tail_sum.add hy_rad_tot_sum).tsum_add hy_kern_tot_sum]
    refine Summable.tsum_le_tsum (fun k => ?_) ((hy_tail_sum.add hy_rad_tot_sum).add hy_kern_tot_sum) hy_sum
    have hBk := hB k
    have hsplit : (1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) + C.tau k = 1 / ((k : ℝ) + 1) := by
      unfold HybridCert.tau; ring
    have hcomb : ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k) +
        (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (C.tRad i) ^ k) + C.nuHat k ≤
        1 / ((k : ℝ) + 1) := by linarith
    calc y k * ((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k) +
          y k * (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (C.tRad i) ^ k) +
          y k * C.nuHat k
        = y k * (((1 - C.R ^ (k + 1)) / ((k : ℝ) + 1) - C.JLower k) +
            (∑ i : Fin C.nRad, C.wRad i * β (C.tRad i) * (C.tRad i) ^ k) + C.nuHat k) := by ring
      _ ≤ y k * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_left hcomb (hy_nn k)
      _ = y k / ((k : ℝ) + 1) := by ring
  exact hstep_A.trans (hstep_mid.trans hstep_B)

end Korenblum68a
