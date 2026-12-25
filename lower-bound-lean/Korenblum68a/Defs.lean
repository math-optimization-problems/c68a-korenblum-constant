module
/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Korenblum68a

/-- The open unit disk `D = {z ∈ ℂ : ‖z‖ < 1}`. -/
noncomputable def unitDisk : Set ℂ := Metric.ball (0 : ℂ) 1

/-- Normalized Bergman `A²(D)` squared norm `(1 / π) ∫_D |f(z)|² dA(z)` in `ℝ≥0∞`. -/
noncomputable def bergmanNormSq (f : ℂ → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z in unitDisk, (‖f z‖ₑ : ℝ≥0∞) ^ 2

/-- Membership in the Bergman space `A²(D)`: holomorphic on `D` with finite `A²` norm. -/
def MemBergman (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f unitDisk ∧ bergmanNormSq f < ⊤

/-- Admissibility of `c` for Korenblum maximum principle on `A²(D)`:
whenever `f, g ∈ A²(D)` satisfy `|f(z)| ≤ |g(z)|` on the annulus `c < |z| < 1`,
we have `‖f‖_{A²}² ≤ ‖g‖_{A²}²`. -/
def KorenblumAdmissible (c : ℝ) : Prop :=
  ∀ f g : ℂ → ℂ, MemBergman f → MemBergman g →
    (∀ z : ℂ, c < ‖z‖ → ‖z‖ < 1 → ‖f z‖ ≤ ‖g z‖) →
    bergmanNormSq f ≤ bergmanNormSq g

/-- Korenblum constant `C_68`: supremum of admissible constants in `(0, 1)`. -/
noncomputable def korenblumConst : ℝ :=
  sSup {c : ℝ | 0 < c ∧ c < 1 ∧ KorenblumAdmissible c}

end Korenblum68a
