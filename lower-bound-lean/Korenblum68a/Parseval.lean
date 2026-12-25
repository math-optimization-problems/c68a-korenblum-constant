module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bergman Space `A²(D)` Parseval Identity

Proves that for every function `f : ℂ → ℂ` holomorphic on `unitDisk = Metric.ball (0 : ℂ) 1`,
its normalized Bergman squared norm equals
`∑' k : ℕ, ENNReal.ofReal (‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1))` in `ℝ≥0∞`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal Real BigOperators

@[expose] public section

namespace Korenblum68a

/-- The `k`-th Taylor coefficient of `f` at `0`: `(k ! : ℂ)⁻¹ * iteratedDeriv k f 0`. -/
noncomputable def taylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ((Nat.factorial k : ℂ)⁻¹) * iteratedDeriv k f 0

/-- Taylor series expansion of `f` at any point `z ∈ unitDisk`. -/
lemma hasSum_taylor_on_disk {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {z : ℂ} (hz : z ∈ unitDisk) :
    HasSum (fun k : ℕ => taylorCoeff f k * z ^ k) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  convert h using 1
  ext k
  unfold taylorCoeff
  simp [smul_eq_mul, mul_comm, mul_left_comm]

/-- Absolute summability of the Taylor series `∑ ‖a_k‖ * r ^ k` for `0 ≤ r < 1`. -/
lemma summable_norm_taylorCoeff_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => ‖taylorCoeff f k‖ * r ^ k) := by
  obtain ⟨r', hrr', hr'1⟩ := exists_between hr1
  have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr'
  have hz : (r' : ℂ) ∈ unitDisk := by
    simp [unitDisk, Metric.mem_ball, abs_of_pos hr'0, hr'1]
  have hsum := (hasSum_taylor_on_disk hf hz).summable
  have h0 : Tendsto (fun k : ℕ => ‖taylorCoeff f k * (r' : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ k, ‖taylorCoeff f k * (r' : ℂ) ^ k‖ ≤ C := by
    rcases h0.bddAbove_range with ⟨C, hC⟩
    exact ⟨C, fun k => hC ⟨k, rfl⟩⟩
  have hq_nn : 0 ≤ r / r' := div_nonneg hr0 hr'0.le
  have hq_lt : r / r' < 1 := (div_lt_one hr'0).mpr hrr'
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
    (fun k => ?_)
    ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left (max C 0))
  have hCk : ‖taylorCoeff f k‖ * r' ^ k ≤ max C 0 := by
    have h1 := hC k
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr'0.le] at h1
    exact h1.trans (le_max_left C 0)
  have hpow : r ^ k = r' ^ k * (r / r') ^ k := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k hr'0.ne')]
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hCk (pow_nonneg hq_nn k)

/-- Orthogonality of complex exponentials on `[0, 2π]`. -/
lemma integral_fourier_exp_mul (m : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) = if m = 0 then 1 else 0 := by
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < 2 * Real.pi by positivity).ne'
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one]
    push_cast
    exact inv_mul_cancel₀ h2pi_ne
  · have hm' : (Complex.I * (m : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => (Complex.I * (m : ℂ))⁻¹ * Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      have h2 := h1.cexp.const_mul (Complex.I * (m : ℂ))⁻¹
      convert h2 using 1
      field_simp [hm']
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous fun θ : ℝ => Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp]
    simp

/-- Fourier coefficients of `θ ↦ f (r * exp (I * θ))` on `[0, 2π]` equal `a_k r^k` for `n = k ≥ 0`
and `0` for `n < 0`. -/
lemma fourierCoeffOn_circle {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * Real.pi)
      (fun θ : ℝ => f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) n =
      if 0 ≤ n then taylorCoeff f n.toNat * (r : ℂ) ^ n.toNat else 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [fourierCoeffOn_eq_integral]
  have hterm : ∀ θ : ℝ,
      fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) •
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      ∑' k : ℕ, (taylorCoeff f k * (r : ℂ) ^ k) *
        Complex.exp (Complex.I * ((k : ℤ) - n : ℤ) * (θ : ℂ)) := by
    intro θ
    have hz : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ∈ unitDisk := by
      have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp [unitDisk, Metric.mem_ball, hn, abs_of_nonneg hr0, hr1]
    rw [← (hasSum_taylor_on_disk hf hz).tsum_eq, smul_eq_mul, ← tsum_mul_left]
    congr 1; ext k
    rw [fourier_coe_apply]
    have hpow : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) ^ k =
        (r : ℂ) ^ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2; ring
    rw [hpow]
    have hexp_mul :
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑θ / ↑(2 * Real.pi - 0)) *
          Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
        Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      have h2piC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast h2pi.ne'
      simp only [sub_zero]
      push_cast
      field_simp [h2piC]
      ring
    calc Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑θ / ↑(2 * Real.pi - 0)) *
          (taylorCoeff f k * ((r : ℂ) ^ k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))))
        = (taylorCoeff f k * (r : ℂ) ^ k) *
          (Complex.exp (2 * ↑Real.pi * Complex.I * ↑(-n) * ↑θ / ↑(2 * Real.pi - 0)) *
            Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
      _ = (taylorCoeff f k * (r : ℂ) ^ k) *
          Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ)) := by rw [hexp_mul]
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) •
        f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑' k : ℕ, (taylorCoeff f k * (r : ℂ) ^ k) *
        Complex.exp (Complex.I * ((k : ℤ) - n : ℤ) * (θ : ℂ)) :=
    intervalIntegral.integral_congr fun θ _ => hterm θ
  rw [hint_eq, sub_zero, one_div, intervalIntegral.integral_of_le h2pi.le]
  let g : ℕ → ℝ → ℂ := fun k θ =>
    (taylorCoeff f k * (r : ℂ) ^ k) * Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))
  have hswap : (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∑' k : ℕ, g k θ) =
      ∑' k : ℕ, ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), g k θ := by
    refine MeasureTheory.integral_tsum (fun k => (by fun_prop : Continuous (g k)).aestronglyMeasurable) ?_
    have hle : ∀ k, (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g k θ‖ₑ) ≤
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖taylorCoeff f k‖ * r ^ k) := by
      intro k
      calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖g k θ‖ₑ
          ≤ ∫⁻ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (‖taylorCoeff f k‖ * r ^ k) := by
            refine setLIntegral_mono' measurableSet_Ioc fun θ _ => ?_
            rw [← ofReal_norm]
            apply ENNReal.ofReal_le_ofReal
            dsimp only [g]
            have hnorm_e : ‖Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))‖ = 1 := by
              have : Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ) =
                  (((((k : ℤ) - n : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
                push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [norm_mul, hnorm_e, mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
        _ = ENNReal.ofReal (‖taylorCoeff f k‖ * r ^ k) * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖taylorCoeff f k‖ * r ^ k) := by
            rw [Real.volume_Ioc, sub_zero, mul_comm]
    have hfin : (∑' k : ℕ, ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖taylorCoeff f k‖ * r ^ k)) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
        (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 k))
        (summable_norm_taylorCoeff_mul_pow hf hr0 hr1)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin (tsum_le_tsum hle)
  rw [hswap]
  simp_rw [← intervalIntegral.integral_of_le h2pi.le, g, intervalIntegral.integral_const_mul]
  rw [Complex.real_smul, ← tsum_mul_left]
  have hterm2 : ∀ k : ℕ,
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((taylorCoeff f k * (r : ℂ) ^ k) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))) =
      if (k : ℤ) = n then taylorCoeff f k * (r : ℂ) ^ k else 0 := by
    intro k
    have hcalc := integral_fourier_exp_mul ((k : ℤ) - n)
    have h2 : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((taylorCoeff f k * (r : ℂ) ^ k) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))) =
        (taylorCoeff f k * (r : ℂ) ^ k) *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * (θ : ℂ))) := by
      push_cast; ring
    rw [h2, hcalc]
    by_cases hkn : (k : ℤ) = n
    · simp [hkn]
    · simp [sub_ne_zero.mpr hkn, hkn]
  simp_rw [hterm2]
  split_ifs with hn
  · lift n to ℕ using hn
    simp
  · have hno : ∀ k : ℕ, (k : ℤ) ≠ n := fun k h => hn (h ▸ Int.natCast_nonneg k)
    simp [hno]

/-- Circle Parseval identity on `|z| = r < 1`. -/
lemma circle_parseval {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ‖taylorCoeff f k‖ ^ 2 * r ^ (2 * k))
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
  classical
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let g : ℝ → ℂ := fun θ => f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
    exact hf.continuousOn.comp_continuous hmap fun θ => by
      have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp [unitDisk, Metric.mem_ball, hn, abs_of_nonneg hr0, hr1]
  have hg_memLp : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
    refine (MeasureTheory.memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable).mpr ?_
    exact ((hg_cont.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hP := hasSum_sq_fourierCoeffOn (a := (0 : ℝ)) (b := 2 * Real.pi) h2pi hg_memLp
  simp only [sub_zero, smul_eq_mul] at hP
  have hP_nat : HasSum (fun k : ℕ => ‖fourierCoeffOn h2pi g (k : ℤ)‖ ^ 2)
      ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2) := by
    have hzero : ∀ n : ℤ, n ∉ Set.range (Nat.cast : ℕ → ℤ) → ‖fourierCoeffOn h2pi g n‖ ^ 2 = 0 := by
      intro n hn
      have hneg : ¬ (0 ≤ n) := by
        intro h0
        exact hn ⟨n.toNat, Int.toNat_of_nonneg h0⟩
      rw [fourierCoeffOn_circle hf hr0 hr1 n, ite_eq_right_iff.mpr (fun h => (hneg h).elim)]
      simp
    have hsub : HasSum (fun n : Set.range (Nat.cast : ℕ → ℤ) => ‖fourierCoeffOn h2pi g n‖ ^ 2)
        ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g θ‖ ^ 2) :=
      (hasSum_subtype_iff_of_support_subset (fun n hn => by
        by_contra h
        exact hn (hzero n h))).mpr hP
    exact (Equiv.ofInjective (Nat.cast : ℕ → ℤ) Nat.cast_injective).hasSum_iff.mpr hsub
  convert hP_nat using 1
  ext k
  rw [fourierCoeffOn_circle hf hr0 hr1 (k : ℤ)]
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hr0, mul_pow, ← pow_mul, mul_comm 2 k]

/-- Helper: indicator of a continuous function on an open set is measurable. -/
lemma measurable_indicator_of_continuousOn_open {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Zero Y]
    {U : Set X} (hU : IsOpen U) {φ : X → Y} (hφ : ContinuousOn φ U) :
    Measurable (Set.indicator U φ) := by
  classical
  intro s hs
  have h1 : (Set.indicator U φ) ⁻¹' s =
      (U ∩ φ ⁻¹' s) ∪ (if (0 : Y) ∈ s then Uᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ U <;> by_cases h0 : (0 : Y) ∈ s <;> simp [hx, h0]
  rw [h1]
  refine MeasurableSet.union ?_ (by split_ifs <;> [exact hU.measurableSet.compl; exact MeasurableSet.empty])
  have hcont_sub : Continuous (fun x : U => φ x) := hφ.domRestrict
  have hms : MeasurableSet ((fun x : U => φ x) ⁻¹' s) := hcont_sub.measurable hs
  have himg : U ∩ φ ⁻¹' s = Subtype.val '' ((fun x : U => φ x) ⁻¹' s) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  rw [himg]
  exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr hms

/-- Bergman space `A²(D)` Parseval identity in `ℝ≥0∞`. -/
theorem bergmanNormSq_eq_tsum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) :
    bergmanNormSq f = ∑' k : ℕ, ENNReal.ofReal (‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1)) := by
  unfold bergmanNormSq
  have hmeas_ind : Measurable (Set.indicator unitDisk fun z => (‖f z‖ₑ : ℝ≥0∞) ^ 2) := by
    have hcont : ContinuousOn (fun z => ENNReal.ofReal (‖f z‖ ^ 2)) unitDisk :=
      ENNReal.continuous_ofReal.comp_continuousOn (hf.continuousOn.norm.pow 2)
    have hfun : (Set.indicator unitDisk fun z => (‖f z‖ₑ : ℝ≥0∞) ^ 2) =
        Set.indicator unitDisk (fun z => ENNReal.ofReal (‖f z‖ ^ 2)) := by
      ext z; by_cases hz : z ∈ unitDisk <;> simp [hz, ENNReal.ofReal_pow, ofReal_norm]
    rw [hfun]
    exact measurable_indicator_of_continuousOn_open Metric.isOpen_ball hcont
  have hpolar : (∫⁻ z in unitDisk, (‖f z‖ₑ : ℝ≥0∞) ^ 2) =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          (‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ : ℝ≥0∞) ^ 2 := by
    have h1 := Complex.lintegral_comp_polarCoord_symm
      (Set.indicator unitDisk fun z => (‖f z‖ₑ : ℝ≥0∞) ^ 2)
    have h2 : (∫⁻ z, Set.indicator unitDisk (fun z => (‖f z‖ₑ : ℝ≥0∞) ^ 2) z) =
        ∫⁻ z in unitDisk, (‖f z‖ₑ : ℝ≥0∞) ^ 2 :=
      lintegral_indicator Metric.isOpen_ball.measurableSet _
    rw [← h2, ← h1, polarCoord_target, Measure.volume_eq_prod, setLIntegral_prod]
    · have hind : ∀ r : ℝ, 0 < r →
          (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • Set.indicator unitDisk (fun z => (‖f z‖ₑ : ℝ≥0∞) ^ 2)
              (Complex.polarCoord.symm (r, θ))) =
          Set.indicator (Set.Ioo (0 : ℝ) 1) (fun r =>
            ENNReal.ofReal r * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
              (‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ : ℝ≥0∞) ^ 2) r := by
        intro r hr0
        have hsymm : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) =
            (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
          intro θ
          apply Complex.ext <;> simp [Complex.polarCoord, Complex.exp_mul_I, mul_comm Complex.I, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
        by_cases hr1 : r < 1
        · rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) 1 from ⟨hr0, hr1⟩)]
          simp_rw [hsymm, smul_eq_mul]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
          rw [Set.indicator_of_mem]
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hr0, hr1]
        · rw [Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) 1 from fun h => hr1 h.2)]
          have hzero : ∀ θ : ℝ, Set.indicator unitDisk (fun z => (‖f z‖ₑ : ℝ≥0∞) ^ 2)
              (Complex.polarCoord.symm (r, θ)) = 0 := by
            intro θ
            rw [hsymm, Set.indicator_of_notMem]
            have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
              rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
            simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hr0, hr1]
          simp_rw [hzero, smul_zero, lintegral_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr => hind r hr]
      rw [setLIntegral_indicator measurableSet_Ioo]
      rw [show Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi 0 = Set.Ioo 0 1 from Set.inter_eq_left.mpr fun _ h => h.1]
    · have hcont_p : Continuous Complex.polarCoord.symm :=
        Complex.equivRealProdCLM.symm.continuous.comp continuous_polarCoord_symm
      exact ((ENNReal.continuous_ofReal.comp continuous_fst).measurable.mul
        (hmeas_ind.comp hcont_p.measurable)).aemeasurable
  have hcircle_enn : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        (‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ : ℝ≥0∞) ^ 2) =
      ENNReal.ofReal (2 * Real.pi) * ∑' k : ℕ, ENNReal.ofReal (‖taylorCoeff f k‖ ^ 2 * r ^ (2 * k)) := by
    intro r hr
    let φ : ℝ → ℝ := fun θ => ‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2
    have hφ_per : Function.Periodic φ (2 * Real.pi) := by
      intro θ
      dsimp only [φ]
      have : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (θ : ℂ)) := by
        push_cast
        rw [mul_add, Complex.exp_add]
        have : Complex.I * (2 * Real.pi) = 2 * Real.pi * Complex.I := by ring
        rw [this, Complex.exp_two_pi_mul_I, mul_one]
      rw [this]
    have hφ_cont : Continuous φ := by
      have hmap : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by fun_prop
      exact (hf.continuousOn.comp_continuous hmap fun θ => by
        have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
          rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
        simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hr.1, hr.2]).norm.pow 2
    have hshift : (∫ θ in (-Real.pi)..Real.pi, φ θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ := by
      have h := hφ_per.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using h
    have hint_eq : (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        (‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ : ℝ≥0∞) ^ 2) =
        ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, φ θ) := by
      rw [setLIntegral_congr Ioo_ae_eq_Ioc,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have heq_f : (fun θ : ℝ => (‖f ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ : ℝ≥0∞) ^ 2) =
          fun θ : ℝ => ENNReal.ofReal (φ θ) := by
        ext θ; dsimp only [φ]; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [heq_f, ← ofReal_integral_eq_lintegral_ofReal
        (hφ_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (ae_of_all _ fun θ => sq_nonneg _)]
    rw [hint_eq, hshift]
    have hP := circle_parseval hf hr.1.le hr.2
    have hsum_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ) =
        (2 * Real.pi) * ∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 * r ^ (2 * k) := by
      have h := hP.tsum_eq
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ
          = (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ) := by
              field_simp [h2pi_ne]
        _ = (2 * Real.pi) * ∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 * r ^ (2 * k) := by rw [← h]
    rw [hsum_eq, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (sq_nonneg _) (pow_nonneg hr.1.le _)) hP.summable]
  rw [hpolar, setLIntegral_congr_fun measurableSet_Ioo fun r hr => by
    rw [hcircle_enn r hr, ← mul_assoc, ← ENNReal.tsum_mul_left]]
  have hmeas_k : ∀ k : ℕ, AEMeasurable (fun r : ℝ =>
      ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi) *
        ENNReal.ofReal (‖taylorCoeff f k‖ ^ 2 * r ^ (2 * k)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun k =>
    (((ENNReal.continuous_ofReal.measurable.mul measurable_const).mul
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul (continuous_pow (2 * k)).measurable)))).aemeasurable
  rw [lintegral_tsum hmeas_k, ← ENNReal.tsum_mul_left]
  congr 1; ext k
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrad_int : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi) *
        ENNReal.ofReal (‖taylorCoeff f k‖ ^ 2 * r ^ (2 * k))) =
      ENNReal.ofReal Real.pi * ENNReal.ofReal (‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1)) := by
    have hfun : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (‖taylorCoeff f k‖ ^ 2 * r ^ (2 * k)) =
        ENNReal.ofReal (Real.pi * ‖taylorCoeff f k‖ ^ 2 * (2 * r ^ (2 * k + 1))) := by
      intro r hr
      rw [← ENNReal.ofReal_mul hr.1.le, ← ENNReal.ofReal_mul (mul_nonneg hr.1.le (by positivity))]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hfun]
    have hIoo_Ioc : (∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.pi * ‖taylorCoeff f k‖ ^ 2 * (2 * r ^ (2 * k + 1)))) =
        ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (Real.pi * ‖taylorCoeff f k‖ ^ 2 * (2 * r ^ (2 * k + 1))) :=
      setLIntegral_congr Ioo_ae_eq_Ioc
    rw [hIoo_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      ((by fun_prop : Continuous fun r : ℝ => Real.pi * ‖taylorCoeff f k‖ ^ 2 * (2 * r ^ (2 * k + 1))).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr =>
        mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg _))
          (mul_nonneg (by norm_num) (pow_nonneg hr.1.le _)))]
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
    rw [← ENNReal.ofReal_mul hpi_pos.le]
    congr 1
    have hden : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k : ℝ) + 1) := by push_cast; ring
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, hden]
    field_simp [hk1]
  rw [hrad_int, ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpi_pos).ne' ENNReal.ofReal_ne_top, one_mul]

end Korenblum68a
