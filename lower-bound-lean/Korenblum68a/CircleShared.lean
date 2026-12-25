module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.KernelIneq

/-!
# Shared Circle Estimate Reduction (Wikström 2026, Proposition 4.6 & Remark 4.8(a))

Algebraic proof (avoiding spectral theory / rank-two eigenvalues) that
for any `f, g` holomorphic on `unitDisk` with `‖f‖ ≤ ‖g‖` on `annulus c`, if on a
circle `|z| = ρ ∈ (c, 1)` the holomorphic quotient `ω = f / g` satisfies the
cross-multiplied chord bound
  `‖ω(ρ e^{iθ}) - ω(ρ e^{iφ})‖² ≤ S² * sin²((θ - φ)/2) * (1 - ‖ω(ρ e^{iθ})‖²) * (1 - ‖ω(ρ e^{iφ})‖²)`
for some `S ≥ 0`, then
  `∑' k, (‖a_k‖² - ‖b_k‖²)₊ * ρ^{2k} ≤ β * ∑' k, (‖b_k‖² - ‖a_k‖²)₊ * ρ^{2k}`
where `σ = (Real.sqrt (1 + S²))⁻¹` and `β = (1 - σ) / (1 + σ) = 1 - 1 / G`
with `G = (1 + Real.sqrt (1 + S²)) / 2`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal Real BigOperators ComplexConjugate

@[expose] public section

namespace Korenblum68a

/-- Positive part of `‖a_k‖² - ‖b_k‖²`. -/
noncomputable def coeffX (f g : ℂ → ℂ) (k : ℕ) : ℝ :=
  max (‖taylorCoeff f k‖ ^ 2 - ‖taylorCoeff g k‖ ^ 2) 0

/-- Positive part of `‖b_k‖² - ‖a_k‖²`. -/
noncomputable def coeffY (f g : ℂ → ℂ) (k : ℕ) : ℝ :=
  max (‖taylorCoeff g k‖ ^ 2 - ‖taylorCoeff f k‖ ^ 2) 0

lemma coeffX_nonneg (f g : ℂ → ℂ) (k : ℕ) : 0 ≤ coeffX f g k := le_max_right _ _
lemma coeffY_nonneg (f g : ℂ → ℂ) (k : ℕ) : 0 ≤ coeffY f g k := le_max_right _ _

lemma coeffX_sub_coeffY (f g : ℂ → ℂ) (k : ℕ) :
    coeffX f g k - coeffY f g k = ‖taylorCoeff f k‖ ^ 2 - ‖taylorCoeff g k‖ ^ 2 := by
  unfold coeffX coeffY
  rcases le_total (‖taylorCoeff f k‖ ^ 2) (‖taylorCoeff g k‖ ^ 2) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma coeffX_le_norm_sq (f g : ℂ → ℂ) (k : ℕ) : coeffX f g k ≤ ‖taylorCoeff f k‖ ^ 2 := by
  unfold coeffX
  exact max_le (by linarith [sq_nonneg ‖taylorCoeff g k‖]) (sq_nonneg _)

lemma coeffY_le_norm_sq (f g : ℂ → ℂ) (k : ℕ) : coeffY f g k ≤ ‖taylorCoeff g k‖ ^ 2 := by
  unfold coeffY
  exact max_le (by linarith [sq_nonneg ‖taylorCoeff f k‖]) (sq_nonneg _)

/-- Elementary scalar inequality behind Remark 4.8(a):
for all `a b λ : ℂ` with `‖λ‖ < 1`,
`(1 - ‖λ‖²) * max (‖b‖² - ‖a‖²) 0 ≤ ‖b - λ * a‖²`. -/
lemma one_sub_norm_sq_mul_pos_part_le (a b lam : ℂ) (hlam : ‖lam‖ < 1) :
    (1 - ‖lam‖ ^ 2) * max (‖b‖ ^ 2 - ‖a‖ ^ 2) 0 ≤ ‖b - lam * a‖ ^ 2 := by
  rcases le_total (‖b‖ ^ 2) (‖a‖ ^ 2) with h | h
  · rw [max_eq_right (by linarith), mul_zero]
    exact sq_nonneg _
  · rw [max_eq_left (by linarith)]
    have htri : ‖b‖ - ‖lam‖ * ‖a‖ ≤ ‖b - lam * a‖ := by
      have := norm_sub_norm_le b (lam * a)
      rwa [norm_mul] at this
    have hsq : (‖b‖ - ‖lam‖ * ‖a‖) ^ 2 ≤ ‖b - lam * a‖ ^ 2 := by
      have hab : ‖a‖ ≤ ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
      have hnn : 0 ≤ ‖b‖ - ‖lam‖ * ‖a‖ := by nlinarith [norm_nonneg a, norm_nonneg lam]
      exact pow_le_pow_left₀ hnn htri 2
    have hid : (‖b‖ - ‖lam‖ * ‖a‖) ^ 2 - (1 - ‖lam‖ ^ 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2) =
        (‖lam‖ * ‖b‖ - ‖a‖) ^ 2 := by ring
    nlinarith [sq_nonneg (‖lam‖ * ‖b‖ - ‖a‖)]

/-- Trig identity: `sin²((θ - φ)/2) = (1 - cos θ cos φ - sin θ sin φ) / 2`. -/
lemma sin_sq_sub_div_two (θ φ : ℝ) :
    Real.sin ((θ - φ) / 2) ^ 2 = (1 - (Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ)) / 2 := by
  have hcos : Real.cos (θ - φ) = 1 - 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
    have := Real.cos_two_mul ((θ - φ) / 2)
    have h2 : 2 * ((θ - φ) / 2) = θ - φ := by ring
    rw [h2, Real.cos_sq'] at this
    linarith
  rw [Real.cos_sub] at hcos
  linarith

/-- Nonnegativity of `∫ L(θ) L(φ) (cos θ cos φ + sin θ sin φ) = (∫ L cos)² + (∫ L sin)²`,
hence `∫∫ L(θ) L(φ) sin²((θ - φ)/2) ≤ (1/2) (∫ L)²`. -/
lemma double_integral_sin_sq_le {L : ℝ → ℝ} (hL_cont : Continuous L) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∫ φ in (0 : ℝ)..(2 * Real.pi), L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2) ≤
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ) ^ 2 := by
  set I0 := ∫ θ in (0 : ℝ)..(2 * Real.pi), L θ
  set Ic := ∫ θ in (0 : ℝ)..(2 * Real.pi), L θ * Real.cos θ
  set Is := ∫ θ in (0 : ℝ)..(2 * Real.pi), L θ * Real.sin θ
  have hinner : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2) =
      (1 / 2 : ℝ) * (L θ * I0 - (L θ * Real.cos θ) * Ic - (L θ * Real.sin θ) * Is) := by
    intro θ
    have hpt : ∀ φ : ℝ, L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2 =
        ((1 / 2 * L θ) * L φ - (1 / 2 * (L θ * Real.cos θ)) * (L φ * Real.cos φ)) -
        (1 / 2 * (L θ * Real.sin θ)) * (L φ * Real.sin φ) := by
      intro φ; rw [sin_sq_sub_div_two]; ring
    rw [intervalIntegral.integral_congr fun φ _ => hpt φ]
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun φ => (1 / 2 * L θ) * L φ - (1 / 2 * (L θ * Real.cos θ)) * (L φ * Real.cos φ)).intervalIntegrable 0 (2 * Real.pi))
        ((by fun_prop : Continuous fun φ => (1 / 2 * (L θ * Real.sin θ)) * (L φ * Real.sin φ)).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun φ => (1 / 2 * L θ) * L φ).intervalIntegrable 0 (2 * Real.pi))
        ((by fun_prop : Continuous fun φ => (1 / 2 * (L θ * Real.cos θ)) * (L φ * Real.cos φ)).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    dsimp only [I0, Ic, Is]; ring
  rw [intervalIntegral.integral_congr fun θ _ => hinner θ, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => L θ * I0 - (L θ * Real.cos θ) * Ic).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun θ => (L θ * Real.sin θ) * Is).intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => L θ * I0).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun θ => (L θ * Real.cos θ) * Ic).intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const]
  dsimp only [I0, Ic, Is]
  nlinarith [sq_nonneg Ic, sq_nonneg Is]

/-- Gram double-integral identity on `[0, 2π]`:
`U * V - ‖W‖² = (1/2) * (2π)⁻² * ∫∫ ‖g(z) f(w) - f(z) g(w)‖² dθ dφ`. -/
lemma gram_double_integral_eq {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    let U : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2
    let V : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖G θ‖ ^ 2
    let W : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * conj (G θ)
    U * V - ‖W‖ ^ 2 =
      (1 / 2 : ℝ) * (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖G θ * F φ - F θ * G φ‖ ^ 2 := by
  intro U V W
  set I_F : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F θ‖ ^ 2
  set I_G : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖G θ‖ ^ 2
  set I_W : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * conj (G θ)
  have hnorm_pt : ∀ θ φ : ℝ,
      ‖G θ * F φ - F θ * G φ‖ ^ 2 =
      ‖G θ‖ ^ 2 * ‖F φ‖ ^ 2 + ‖F θ‖ ^ 2 * ‖G φ‖ ^ 2 -
        2 * ((G θ * conj (F θ)) * (F φ * conj (G φ))).re := by
    intro θ φ
    have h1 : ‖G θ * F φ - F θ * G φ‖ ^ 2 =
        ‖G θ * F φ‖ ^ 2 + ‖F θ * G φ‖ ^ 2 - 2 * ((G θ * F φ) * conj (F θ * G φ)).re := by
      have hc := Complex.normSq_sub (G θ * F φ) (F θ * G φ)
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hc
      linarith
    rw [h1, norm_mul, norm_mul, mul_pow, mul_pow]
    congr 2
    rw [map_mul]
    congr 1; ring
  have hinner : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), ‖G θ * F φ - F θ * G φ‖ ^ 2) =
      ‖G θ‖ ^ 2 * I_F + ‖F θ‖ ^ 2 * I_G - 2 * ((G θ * conj (F θ)) * I_W).re := by
    intro θ
    rw [intervalIntegral.integral_congr fun φ _ => hnorm_pt θ φ]
    have hc3_c : Continuous fun φ : ℝ => (G θ * conj (F θ)) * (F φ * conj (G φ)) :=
      continuous_const.mul (hF.mul (Complex.continuous_conj.comp hG))
    rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun φ => ‖G θ‖ ^ 2 * ‖F φ‖ ^ 2 + ‖F θ‖ ^ 2 * ‖G φ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi))
        ((by fun_prop : Continuous fun φ => 2 * ((G θ * conj (F θ)) * (F φ * conj (G φ))).re).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun φ => ‖G θ‖ ^ 2 * ‖F φ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi))
        ((by fun_prop : Continuous fun φ => ‖F θ‖ ^ 2 * ‖G φ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hre : (∫ φ in (0 : ℝ)..(2 * Real.pi), ((G θ * conj (F θ)) * (F φ * conj (G φ))).re) =
        ((G θ * conj (F θ)) * I_W).re := by
      have hlin := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
        (hc3_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      simpa only [Complex.reCLM_apply, intervalIntegral.integral_const_mul] using hlin
    rw [hre]
  rw [intervalIntegral.integral_congr fun θ _ => hinner θ]
  have hc3_c : Continuous fun θ : ℝ => (G θ * conj (F θ)) * I_W :=
    (hG.mul (Complex.continuous_conj.comp hF)).mul continuous_const
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ => ‖G θ‖ ^ 2 * I_F + ‖F θ‖ ^ 2 * I_G).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun θ => 2 * ((G θ * conj (F θ)) * I_W).re).intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun θ => ‖G θ‖ ^ 2 * I_F).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous fun θ => ‖F θ‖ ^ 2 * I_G).intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul]
  have hre2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((G θ * conj (F θ)) * I_W).re) = ‖I_W‖ ^ 2 := by
    have hlin := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
      (hc3_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    have hconj_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), G θ * conj (F θ)) = conj I_W := by
      have hc0 : Continuous fun θ : ℝ => F θ * conj (G θ) := hF.mul (Complex.continuous_conj.comp hG)
      have hlin2 := ContinuousLinearMap.intervalIntegral_comp_comm Complex.conjCLE.toContinuousLinearMap
        (hc0.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      have hpt2 : ∀ θ : ℝ, Complex.conjCLE (F θ * conj (G θ)) = G θ * conj (F θ) := by
        intro θ; simp [mul_comm]
      simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, hpt2] using hlin2
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((G θ * conj (F θ)) * I_W).re) =
        ((∫ θ in (0 : ℝ)..(2 * Real.pi), G θ * conj (F θ)) * I_W).re := by
      simpa only [Complex.reCLM_apply, intervalIntegral.integral_mul_const] using hlin
    rw [h1, hconj_int, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre2]
  have hW_norm : ‖W‖ ^ 2 = (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * ‖I_W‖ ^ 2 := by
    dsimp only [W]
    rw [norm_mul, norm_inv, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), mul_pow]
    ring
  rw [hW_norm]
  dsimp only [U, V, I_F, I_G]
  ring

/-- Helper: continuous nonnegative function with zero integral on `[0, 2π]` vanishes everywhere on `[0, 2π]`. -/
lemma eq_zero_on_Icc_of_integral_eq_zero {L : ℝ → ℝ} (hL_cont : Continuous L)
    (hL_nn : ∀ θ, 0 ≤ L θ) (h0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ) = 0) :
    ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), L θ = 0 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun θ => hL_nn θ) (hL_cont.intervalIntegrable 0 (2 * Real.pi))).mp h0
  intro θ hθ
  by_contra hne
  have hpos : 0 < L θ := lt_of_le_of_ne (hL_nn θ) (Ne.symm hne)
  have hopen : IsOpen {x : ℝ | 0 < L x} := isOpen_lt continuous_const hL_cont
  obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hopen θ hpos
  let a' := max 0 (θ - δ / 2)
  let b' := min (2 * Real.pi) (θ + δ / 2)
  have hab : a' < b' := by
    dsimp only [a', b']
    simp only [lt_min_iff, max_lt_iff]
    refine ⟨⟨h2pi, by linarith [hθ.2]⟩, ⟨by linarith [hθ.1], by linarith⟩⟩
  have hsub_uIoc : Set.Ioo a' b' ⊆ Set.Ioc (0 : ℝ) (2 * Real.pi) ∪ Set.Ioc (2 * Real.pi) 0 := by
    intro x hx
    exact Or.inl ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, (hx.2.trans_le (min_le_left _ _)).le⟩
  have hpos_on : ∀ x ∈ Set.Ioo a' b', 0 < L x := fun x hx => by
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_right 0 (θ - δ / 2), hx.1]
    · linarith [min_le_right (2 * Real.pi) (θ + δ / 2), hx.2]
  have hzero_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioo a' b')), L x = 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub_uIoc h
  have h1 : (volume.restrict (Set.Ioo a' b')) {x | L x ≠ 0} = 0 := by
    rwa [ae_iff] at hzero_ae
  have h2 : (volume.restrict (Set.Ioo a' b')) (Set.Ioo a' b') = 0 :=
    measure_mono_null (fun x hx => (hpos_on x hx).ne') h1
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_self, Real.volume_Ioo] at h2
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h2

/-- **Main Shared Circle Reduction (Wikström 2026, Proposition 4.6 via Remark 4.8(a)).** -/
theorem circle_estimate_of_chord_bound
    {c ρ S : ℝ} (hc0 : 0 < c) (hρ_lo : c < ρ) (hρ_hi : ρ < 1) (_hS : 0 ≤ S)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) (hg : DifferentiableOn ℂ g unitDisk)
    (hdom : ∀ z ∈ annulus c, ‖f z‖ ≤ ‖g z‖)
    (hchord : ∀ (ω : ℂ → ℂ), DifferentiableOn ℂ ω (annulus c) →
      (∀ z ∈ annulus c, ‖ω z‖ ≤ 1) →
      ∀ θ φ : ℝ,
        ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) -
          ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 ≤
        S ^ 2 * Real.sin ((θ - φ) / 2) ^ 2 *
          (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) *
          (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2)) :
    let σ : ℝ := (Real.sqrt (1 + S ^ 2))⁻¹
    let β : ℝ := (1 - σ) / (1 + σ)
    (∑' k : ℕ, coeffX f g k * (ρ ^ 2) ^ k) ≤ β * (∑' k : ℕ, coeffY f g k * (ρ ^ 2) ^ k) := by
  intro σ β
  have hρ0 : 0 < ρ := hc0.trans hρ_lo
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set R_S : ℝ := Real.sqrt (1 + S ^ 2)
  have hRS_ge1 : 1 ≤ R_S := by
    have h1 : (1 : ℝ) ≤ 1 + S ^ 2 := by linarith [sq_nonneg S]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + S ^ 2) := Real.sqrt_le_sqrt h1
  have hRS_sq : R_S ^ 2 = 1 + S ^ 2 := Real.sq_sqrt (by positivity)
  set G : ℝ := (1 + R_S) / 2
  have hG_ge1 : 1 ≤ G := by dsimp only [G]; linarith
  have hG_pos : 0 < G := by linarith
  have hG_sq : G ^ 2 - G = S ^ 2 / 4 := by dsimp only [G]; nlinarith [hRS_sq]
  have hβ_eq : β = 1 - 1 / G := by
    dsimp only [β, σ, G]
    have hRS_ne : R_S ≠ 0 := by linarith
    have h1 : 1 + R_S ≠ 0 := by linarith
    have h2 : 1 + R_S⁻¹ ≠ 0 := by positivity
    field_simp [hRS_ne, h1, h2]
    ring
  have hPf := circle_parseval hf hρ0.le hρ_hi
  have hPg := circle_parseval hg hρ0.le hρ_hi
  have hX_sum : Summable (fun k : ℕ => coeffX f g k * (ρ ^ 2) ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffX_nonneg f g k) (pow_nonneg (sq_nonneg ρ) k))
      (fun k => mul_le_mul_of_nonneg_right (coeffX_le_norm_sq f g k) (pow_nonneg (sq_nonneg ρ) k))
      (hPf.summable.congr fun k => by rw [← pow_mul])
  have hY_sum : Summable (fun k : ℕ => coeffY f g k * (ρ ^ 2) ^ k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffY_nonneg f g k) (pow_nonneg (sq_nonneg ρ) k))
      (fun k => mul_le_mul_of_nonneg_right (coeffY_le_norm_sq f g k) (pow_nonneg (sq_nonneg ρ) k))
      (hPg.summable.congr fun k => by rw [← pow_mul])
  set X : ℝ := ∑' k : ℕ, coeffX f g k * (ρ ^ 2) ^ k
  set Y : ℝ := ∑' k : ℕ, coeffY f g k * (ρ ^ 2) ^ k
  set F_c : ℝ → ℂ := fun θ => f ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  set G_c : ℝ → ℂ := fun θ => g ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
  set U : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F_c θ‖ ^ 2
  set V : ℝ := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖G_c θ‖ ^ 2
  set W : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_c θ * conj (G_c θ)
  set D : ℝ := V - U
  have hU_eq : U = ∑' k : ℕ, ‖taylorCoeff f k‖ ^ 2 * (ρ ^ 2) ^ k := by
    rw [← hPf.tsum_eq]; congr 1; ext k; rw [← pow_mul]
  have hV_eq : V = ∑' k : ℕ, ‖taylorCoeff g k‖ ^ 2 * (ρ ^ 2) ^ k := by
    rw [← hPg.tsum_eq]; congr 1; ext k; rw [← pow_mul]
  have hD_eq : D = Y - X := by
    dsimp only [D, Y, X]
    rw [hV_eq, hU_eq, ← (hPg.summable.congr fun k => by rw [← pow_mul]).tsum_sub
        (hPf.summable.congr fun k => by rw [← pow_mul]), ← hY_sum.tsum_sub hX_sum]
    congr 1; ext k
    have hxy := coeffX_sub_coeffY f g k
    linear_combination ((ρ ^ 2) ^ k) * hxy
  have hU_nn : 0 ≤ U := by
    rw [hU_eq]; exact tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg ρ) k)
  suffices hYG : Y ≤ G * D by
    rw [hβ_eq, hD_eq] at *
    have hG_ne : G ≠ 0 := hG_pos.ne'
    have h1 : G * X ≤ (G - 1) * Y := by linarith
    calc X = (G * X) / G := by field_simp [hG_ne]
      _ ≤ ((G - 1) * Y) / G := div_le_div_of_nonneg_right h1 hG_pos.le
      _ = (1 - 1 / G) * Y := by field_simp [hG_ne]
  by_cases hg0 : ∃ z ∈ unitDisk, g z ≠ 0
  · obtain ⟨ω, hω_diff, hω_norm, hω_eq⟩ := exists_holomorphic_quotient hf hg hg0 hdom
    have hmap_mem : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ annulus c := by
      intro θ
      have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
      simp [annulus, hn, abs_of_pos hρ0, hρ_lo, hρ_hi]
    have hFc_cont : Continuous F_c :=
      hf.continuousOn.comp_continuous (by fun_prop) fun θ => annulus_subset_unitDisk (hmap_mem θ)
    have hGc_cont : Continuous G_c :=
      hg.continuousOn.comp_continuous (by fun_prop) fun θ => annulus_subset_unitDisk (hmap_mem θ)
    let L : ℝ → ℝ := fun θ => ‖G_c θ‖ ^ 2 - ‖F_c θ‖ ^ 2
    have hL_cont : Continuous L := (hGc_cont.norm.pow 2).sub (hFc_cont.norm.pow 2)
    have hL_nn : ∀ θ : ℝ, 0 ≤ L θ := by
      intro θ; dsimp only [L]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (hdom _ (hmap_mem θ)) 2)
    have hD_int : D = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), L θ := by
      dsimp only [D, V, U, L]
      rw [← mul_sub, ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ => ‖G_c θ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi))
        ((by fun_prop : Continuous fun θ => ‖F_c θ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi))]
    have hD_nn : 0 ≤ D := by
      rw [hD_int]
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg h2pi.le fun θ _ => hL_nn θ)
    have hUV_W : U * V - ‖W‖ ^ 2 ≤ (G ^ 2 - G) * D ^ 2 := by
      rw [gram_double_integral_eq hFc_cont hGc_cont]
      have hpt_bound : ∀ θ φ : ℝ,
          ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2 ≤
          S ^ 2 * (L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2) := by
        intro θ φ
        have hFθ : F_c θ = ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * G_c θ := hω_eq _ (hmap_mem θ)
        have hFφ : F_c φ = ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) * G_c φ := hω_eq _ (hmap_mem φ)
        have hΔ : G_c θ * F_c φ - F_c θ * G_c φ =
            G_c θ * G_c φ * (ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) -
              ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) := by
          rw [hFθ, hFφ]; ring
        have hLθ : L θ = ‖G_c θ‖ ^ 2 * (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
          dsimp only [L]; rw [hFθ, norm_mul, mul_pow]; ring
        have hLφ : L φ = ‖G_c φ‖ ^ 2 * (1 - ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2) := by
          dsimp only [L]; rw [hFφ, norm_mul, mul_pow]; ring
        have hch := hchord ω hω_diff hω_norm θ φ
        rw [norm_sub_rev] at hch
        rw [hΔ, norm_mul, norm_mul, mul_pow, mul_pow, hLθ, hLφ]
        calc ‖G_c θ‖ ^ 2 * ‖G_c φ‖ ^ 2 *
              ‖ω (↑ρ * Complex.exp (Complex.I * ↑φ)) - ω (↑ρ * Complex.exp (Complex.I * ↑θ))‖ ^ 2
            ≤ ‖G_c θ‖ ^ 2 * ‖G_c φ‖ ^ 2 *
              (S ^ 2 * Real.sin ((θ - φ) / 2) ^ 2 *
                (1 - ‖ω (↑ρ * Complex.exp (Complex.I * ↑θ))‖ ^ 2) *
                (1 - ‖ω (↑ρ * Complex.exp (Complex.I * ↑φ))‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hch (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = S ^ 2 * (‖G_c θ‖ ^ 2 * (1 - ‖ω (↑ρ * Complex.exp (Complex.I * ↑θ))‖ ^ 2) *
                (‖G_c φ‖ ^ 2 * (1 - ‖ω (↑ρ * Complex.exp (Complex.I * ↑φ))‖ ^ 2)) *
                Real.sin ((θ - φ) / 2) ^ 2) := by ring
      have h_int_mono :
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2) ≤
          S ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        have hinner_le : ∀ θ : ℝ,
            (∫ φ in (0 : ℝ)..(2 * Real.pi), ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2) ≤
            S ^ 2 * ∫ φ in (0 : ℝ)..(2 * Real.pi), L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2 := by
          intro θ
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_mono_on h2pi.le
            ((by fun_prop : Continuous fun φ : ℝ => ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi))
            ((by fun_prop : Continuous fun φ : ℝ => S ^ 2 * (L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2)).intervalIntegrable 0 (2 * Real.pi))
          intro φ _; exact hpt_bound θ φ
        have hcL : Continuous fun θ : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2 :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop : Continuous fun p : ℝ × ℝ => ‖G_c p.1 * F_c p.2 - F_c p.1 * G_c p.2‖ ^ 2) 0 (2 * Real.pi)
        have hcR : Continuous fun θ : ℝ => S ^ 2 * ∫ φ in (0 : ℝ)..(2 * Real.pi), L θ * L φ * Real.sin ((θ - φ) / 2) ^ 2 :=
          continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop : Continuous fun p : ℝ × ℝ => L p.1 * L p.2 * Real.sin ((p.1 - p.2) / 2) ^ 2) 0 (2 * Real.pi))
        exact intervalIntegral.integral_mono_on h2pi.le (hcL.intervalIntegrable 0 (2 * Real.pi))
          (hcR.intervalIntegrable 0 (2 * Real.pi)) fun θ _ => hinner_le θ
      have hdbl := double_integral_sin_sq_le hL_cont
      calc (1 / 2 : ℝ) * (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2
          ≤ (1 / 2 : ℝ) * (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
            (S ^ 2 * ((1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ) ^ 2)) := by
              have h1 := h_int_mono.trans (mul_le_mul_of_nonneg_left hdbl (sq_nonneg S))
              exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (S ^ 2 / 4) * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), L θ) ^ 2 := by ring
        _ = (G ^ 2 - G) * D ^ 2 := by rw [← hG_sq, ← hD_int]
    by_cases hD0 : D = 0
    · rw [hD0, mul_zero]
      have h_int_L0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), L θ) = 0 := by
        rw [hD_int] at hD0
        exact (mul_eq_zero.mp hD0).resolve_left (by positivity)
      have hL_zero := eq_zero_on_Icc_of_integral_eq_zero hL_cont hL_nn h_int_L0
      by_cases hG_all0 : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), G_c φ = 0
      · have hV0 : V = 0 := by
          dsimp only [V]
          have h0 : (∫ φ in (0 : ℝ)..(2 * Real.pi), ‖G_c φ‖ ^ 2) = ∫ _φ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) :=
            intervalIntegral.integral_congr fun φ hφ => by
              rw [Set.uIcc_of_le h2pi.le] at hφ
              rw [hG_all0 φ hφ, norm_zero, zero_pow two_ne_zero]
          rw [h0, intervalIntegral.integral_zero, mul_zero]
        have hY_le_V : Y ≤ V := by
          rw [hV_eq]; exact Summable.tsum_le_tsum (fun k =>
            mul_le_mul_of_nonneg_right (coeffY_le_norm_sq f g k) (pow_nonneg (sq_nonneg ρ) k))
            hY_sum (hPg.summable.congr fun k => by rw [← pow_mul])
        linarith
      · push Not at hG_all0
        obtain ⟨φ₀, hφ₀, hGφ₀⟩ := hG_all0
        let lam : ℂ := ω ((ρ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)))
        have hlam_norm : ‖lam‖ = 1 := by
          have hL0 := hL_zero φ₀ hφ₀
          dsimp only [L] at hL0
          have hFφ₀ : F_c φ₀ = lam * G_c φ₀ := hω_eq _ (hmap_mem φ₀)
          rw [hFφ₀, norm_mul, mul_pow] at hL0
          have hGsq : ‖G_c φ₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hGφ₀)
          have hfac : (1 - ‖lam‖ ^ 2) * ‖G_c φ₀‖ ^ 2 = 0 := by linarith
          have hsq1 : ‖lam‖ ^ 2 = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hGsq)).symm
          nlinarith [norm_nonneg lam]
        have hF_eq_lam_G : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), F_c θ = lam * G_c θ := by
          intro θ _
          have hch := hchord ω hω_diff hω_norm θ φ₀
          rw [hlam_norm, one_pow, sub_self, mul_zero] at hch
          have hsq0 : ‖ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) - lam‖ ^ 2 = 0 :=
            le_antisymm hch (sq_nonneg _)
          have hω_eq_lam : ω ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = lam :=
            sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
          dsimp only [F_c, G_c]; rw [hω_eq _ (hmap_mem θ), hω_eq_lam]
        have hcoeff_eq : ∀ k : ℕ, ‖taylorCoeff f k‖ = ‖taylorCoeff g k‖ := by
          intro k
          have hfc_f := fourierCoeffOn_circle hf hρ0.le hρ_hi (k : ℤ)
          have hfc_g := fourierCoeffOn_circle hg hρ0.le hρ_hi (k : ℤ)
          simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hfc_f hfc_g
          have hfc_eq : fourierCoeffOn h2pi F_c (k : ℤ) = lam * fourierCoeffOn h2pi G_c (k : ℤ) := by
            rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
            have hcongr1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
                fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) • F_c θ) =
                ∫ θ in (0 : ℝ)..(2 * Real.pi),
                lam * (fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) • G_c θ) :=
              intervalIntegral.integral_congr fun θ hθ => by
                rw [Set.uIcc_of_le h2pi.le] at hθ
                rw [hF_eq_lam_G θ hθ, smul_eq_mul, smul_eq_mul]; ring
            rw [hcongr1, intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul]; ring
          have hrel : taylorCoeff f k * (ρ : ℂ) ^ k = lam * (taylorCoeff g k * (ρ : ℂ) ^ k) := by
            rw [← hfc_f, ← hfc_g]; exact hfc_eq
          have hρC : (ρ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hρ0.ne')
          have htk : taylorCoeff f k = lam * taylorCoeff g k :=
            mul_right_cancel₀ hρC (by linear_combination hrel)
          rw [htk, norm_mul, hlam_norm, one_mul]
        have hY0 : Y = 0 := by
          dsimp only [Y]
          have : (fun k : ℕ => coeffY f g k * (ρ ^ 2) ^ k) = fun _ => 0 := by
            ext k; unfold coeffY; rw [hcoeff_eq k, sub_self, max_self, zero_mul]
          rw [this, tsum_zero]
        exact hY0.le
    · have hD_pos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      have hden_pos : 0 < G * D + U := add_pos_of_pos_of_nonneg (mul_pos hG_pos hD_pos) hU_nn
      let lam : ℂ := conj W / ((G * D + U : ℝ) : ℂ)
      have hlam_norm : ‖lam‖ = ‖W‖ / (G * D + U) := by
        dsimp only [lam]
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      have hW_le_UV : ‖W‖ ^ 2 ≤ U * V := by
        have hgram := gram_double_integral_eq hFc_cont hGc_cont
        have hnn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
            ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2 :=
          intervalIntegral.integral_nonneg h2pi.le fun θ _ =>
            intervalIntegral.integral_nonneg h2pi.le fun φ _ => sq_nonneg _
        have hprod : 0 ≤ (1 / 2 : ℝ) * (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ φ in (0 : ℝ)..(2 * Real.pi),
              ‖G_c θ * F_c φ - F_c θ * G_c φ‖ ^ 2 := mul_nonneg (by positivity) hnn
        linarith
      have hlam_lt1 : ‖lam‖ < 1 := by
        rw [hlam_norm, div_lt_one hden_pos]
        have hsq : ‖W‖ ^ 2 < (G * D + U) ^ 2 := by
          have hV_eq_UD : V = U + D := by dsimp only [D]; ring
          have hdiff : (G * D + U) ^ 2 - U * V = G ^ 2 * D ^ 2 + (2 * G - 1) * D * U := by
            rw [hV_eq_UD]; ring
          have hpos1 : 0 < G ^ 2 * D ^ 2 := mul_pos (sq_pos_of_pos hG_pos) (sq_pos_of_pos hD_pos)
          have hnn2 : 0 ≤ (2 * G - 1) * D * U :=
            mul_nonneg (mul_nonneg (by linarith) hD_pos.le) hU_nn
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 hden_pos.le hsq
      let h_comb : ℂ → ℂ := fun z => g z - lam * f z
      have hh_diff : DifferentiableOn ℂ h_comb unitDisk := hg.sub ((differentiableOn_const lam).mul hf)
      have hPh := circle_parseval hh_diff hρ0.le hρ_hi
      have hcoeff_h : ∀ k : ℕ, taylorCoeff h_comb k = taylorCoeff g k - lam * taylorCoeff f k := by
        intro k
        have hfc_h := fourierCoeffOn_circle hh_diff hρ0.le hρ_hi (k : ℤ)
        have hfc_g := fourierCoeffOn_circle hg hρ0.le hρ_hi (k : ℤ)
        have hfc_f := fourierCoeffOn_circle hf hρ0.le hρ_hi (k : ℤ)
        simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at hfc_h hfc_g hfc_f
        have hfc_rel : fourierCoeffOn h2pi (fun θ => h_comb ((ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (k : ℤ) =
            fourierCoeffOn h2pi G_c (k : ℤ) - lam * fourierCoeffOn h2pi F_c (k : ℤ) := by
          rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
          have hc_four : Continuous fun θ : ℝ => fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) :=
            (fourier (-(k : ℤ))).continuous.comp (AddCircle.continuous_mk' _)
          have h1 : ∀ θ : ℝ, fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) • (G_c θ - lam * F_c θ) =
              fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) • G_c θ -
              lam * (fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) • F_c θ) := by
            intro θ; simp only [smul_eq_mul]; ring
          rw [intervalIntegral.integral_congr fun θ _ => h1 θ,
            intervalIntegral.integral_sub
              ((by fun_prop : Continuous fun θ : ℝ => fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) • G_c θ).intervalIntegrable 0 (2 * Real.pi))
              ((by fun_prop : Continuous fun θ : ℝ => lam * (fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) • F_c θ)).intervalIntegrable 0 (2 * Real.pi)),
            intervalIntegral.integral_const_mul]
          simp only [Complex.real_smul]; ring
        have hρC : (ρ : ℂ) ^ k ≠ 0 := pow_ne_zero k (Complex.ofReal_ne_zero.mpr hρ0.ne')
        have hrel : taylorCoeff h_comb k * (ρ : ℂ) ^ k =
            (taylorCoeff g k - lam * taylorCoeff f k) * (ρ : ℂ) ^ k := by
          rw [← hfc_h]; linear_combination hfc_rel + hfc_g - lam * hfc_f
        exact mul_right_cancel₀ hρC hrel
      have hY_le_M : (1 - ‖lam‖ ^ 2) * Y ≤
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖G_c θ - lam * F_c θ‖ ^ 2 := by
        rw [← hPh.tsum_eq]
        dsimp only [Y]
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun k => ?_) (hY_sum.mul_left _) hPh.summable
        rw [hcoeff_h k, ← pow_mul]
        calc (1 - ‖lam‖ ^ 2) * (coeffY f g k * ρ ^ (2 * k))
            = ((1 - ‖lam‖ ^ 2) * coeffY f g k) * ρ ^ (2 * k) := by ring
          _ ≤ ‖taylorCoeff g k - lam * taylorCoeff f k‖ ^ 2 * ρ ^ (2 * k) :=
              mul_le_mul_of_nonneg_right
                (one_sub_norm_sq_mul_pos_part_le (taylorCoeff f k) (taylorCoeff g k) lam hlam_lt1)
                (pow_nonneg hρ0.le _)
      have hM_eq : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖G_c θ - lam * F_c θ‖ ^ 2 =
          V - 2 * (lam * W).re + ‖lam‖ ^ 2 * U := by
        have hpt : ∀ θ : ℝ, ‖G_c θ - lam * F_c θ‖ ^ 2 =
            ‖G_c θ‖ ^ 2 + ‖lam‖ ^ 2 * ‖F_c θ‖ ^ 2 - 2 * (lam * (F_c θ * conj (G_c θ))).re := by
          intro θ
          have hc := Complex.normSq_sub (G_c θ) (lam * F_c θ)
          rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
            norm_mul, mul_pow] at hc
          have hre_conj : (G_c θ * conj (lam * F_c θ)).re = (lam * (F_c θ * conj (G_c θ))).re := by
            have := Complex.conj_re (G_c θ * conj (lam * F_c θ))
            rw [← this]; congr 1; simp [map_mul]; ring
          linarith
        rw [intervalIntegral.integral_congr fun θ _ => hpt θ]
        have hc3_c : Continuous fun θ : ℝ => lam * (F_c θ * conj (G_c θ)) :=
          continuous_const.mul (hFc_cont.mul (Complex.continuous_conj.comp hGc_cont))
        rw [intervalIntegral.integral_sub
            ((by fun_prop : Continuous fun θ => ‖G_c θ‖ ^ 2 + ‖lam‖ ^ 2 * ‖F_c θ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi))
            ((by fun_prop : Continuous fun θ => 2 * (lam * (F_c θ * conj (G_c θ))).re).intervalIntegrable 0 (2 * Real.pi)),
          intervalIntegral.integral_add
            ((by fun_prop : Continuous fun θ => ‖G_c θ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi))
            ((by fun_prop : Continuous fun θ => ‖lam‖ ^ 2 * ‖F_c θ‖ ^ 2).intervalIntegrable 0 (2 * Real.pi)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have hre_int : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (lam * (F_c θ * conj (G_c θ))).re =
            (lam * W).re := by
          have hlin := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
            (hc3_c.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
          have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), (lam * (F_c θ * conj (G_c θ))).re) =
              (lam * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_c θ * conj (G_c θ)).re := by
            simpa only [Complex.reCLM_apply, intervalIntegral.integral_const_mul] using hlin
          rw [h1]
          dsimp only [W]
          have h2 : lam * ((2 * Real.pi : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_c θ * conj (G_c θ)) =
              (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (lam * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_c θ * conj (G_c θ)) := by
            push_cast; ring
          rw [h2, Complex.re_ofReal_mul]
        dsimp only [U, V]
        linarith
      have hlam_W_re : (lam * W).re = ‖W‖ ^ 2 / (G * D + U) := by
        dsimp only [lam]
        have h1 : conj W / ((G * D + U : ℝ) : ℂ) * W = ((‖W‖ ^ 2 / (G * D + U) : ℝ) : ℂ) := by
          have hmul : conj W * W = ((‖W‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [div_mul_eq_mul_div, hmul]; push_cast; rfl
        rw [h1, Complex.ofReal_re]
      have hM_le_GD : V - 2 * (lam * W).re + ‖lam‖ ^ 2 * U ≤ G * D * (1 - ‖lam‖ ^ 2) := by
        rw [hlam_W_re, hlam_norm]
        have hV_eq_UD : V = U + D := by dsimp only [D]; ring
        have hden_ne : G * D + U ≠ 0 := hden_pos.ne'
        have hdiff : G * D * (1 - (‖W‖ / (G * D + U)) ^ 2) -
            (V - 2 * (‖W‖ ^ 2 / (G * D + U)) + (‖W‖ / (G * D + U)) ^ 2 * U) =
            ((G ^ 2 - G) * D ^ 2 - (U * V - ‖W‖ ^ 2)) / (G * D + U) := by
          rw [hV_eq_UD]; field_simp [hden_ne]; ring
        have hnn : 0 ≤ ((G ^ 2 - G) * D ^ 2 - (U * V - ‖W‖ ^ 2)) / (G * D + U) :=
          div_nonneg (by linarith [hUV_W]) hden_pos.le
        linarith
      have h1_sub_pos : 0 < 1 - ‖lam‖ ^ 2 := sub_pos.mpr (by rw [← one_pow 2]; exact pow_lt_pow_left₀ hlam_lt1 (norm_nonneg lam) two_ne_zero)
      have hcomb : (1 - ‖lam‖ ^ 2) * Y ≤ (1 - ‖lam‖ ^ 2) * (G * D) := by
        calc (1 - ‖lam‖ ^ 2) * Y
            ≤ V - 2 * (lam * W).re + ‖lam‖ ^ 2 * U := hM_eq ▸ hY_le_M
          _ ≤ G * D * (1 - ‖lam‖ ^ 2) := hM_le_GD
          _ = (1 - ‖lam‖ ^ 2) * (G * D) := by ring
      exact le_of_mul_le_mul_left hcomb h1_sub_pos
  · push Not at hg0
    have hb0 : ∀ k : ℕ, taylorCoeff g k = 0 := by
      intro k; unfold taylorCoeff
      have h0 : iteratedDeriv k g 0 = iteratedDeriv k (0 : ℂ → ℂ) 0 := by
        refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
        exact hg0 z hz
      simp [h0]
    have hY0 : Y = 0 := by
      dsimp only [Y]
      have : (fun k : ℕ => coeffY f g k * (ρ ^ 2) ^ k) = fun _ => 0 := by
        ext k; unfold coeffY; rw [hb0 k, norm_zero, zero_pow two_ne_zero]
        rw [max_eq_right (by linarith [sq_nonneg ‖taylorCoeff f k‖]), zero_mul]
      rw [this, tsum_zero]
    have hD0_ge : 0 ≤ D := by
      have hU0 : U = 0 := by
        dsimp only [U]
        have hf0 : ∀ θ : ℝ, F_c θ = 0 := by
          intro θ
          have hmem : (ρ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ annulus c := by
            have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
              rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
            simp [annulus, hn, abs_of_pos hρ0, hρ_lo, hρ_hi]
          have h1 := hdom _ hmem
          rw [hg0 _ (annulus_subset_unitDisk hmem), norm_zero] at h1
          exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
        simp [hf0]
      have hV0 : V = 0 := by
        dsimp only [V]
        have : ∀ θ : ℝ, G_c θ = 0 := fun θ => hg0 _ (by
          have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
            rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
          simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hρ0, hρ_hi])
        simp [this]
      dsimp only [D]; linarith
    rw [hY0]; exact mul_nonneg hG_pos.le hD0_ge

end Korenblum68a
