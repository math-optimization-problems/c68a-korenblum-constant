module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.BlockCheckers
public import Korenblum68a.ElemTaylor
public import Korenblum68a.ThetaChord

/-!
# Soundness of Pure-`Nat` Theta, `β`, `γ_R`, and Log Enclosures

Connects the kernel-checked `Bool` validators in `BlockCheckers.lean` to the real
analytic functions `phiInf`, `sigmaTheta`, `betaTheta`, `Real.exp`, and `Real.log`:
1. `powBounds_sound`: exact soundness of binary exponentiation `powBounds`.
2. `phiBounds_sound`: exact two-sided enclosure for `phiInf q x`.
3. `certGlobalGeom_sound`: certifies `certKappaLo / S ≤ Φ(c)²` and `certGammaNum / certGammaDen ≤ γ_R`.
4. `certRadAtoms_sound`: certifies `q ≤ t_i ≤ R`, `betaTheta c t_i ≤ bHi / S`, and
   `exp(-nlHi / L) ≤ t_i / R ≤ exp(-nlLo / L)` for all 28 radial atoms.
5. `certRNlog_sound`: certifies `exp(-certRNlogHi / L) ≤ R ≤ exp(-certRNlogLo / L)`.
-/

@[expose] public section

namespace Korenblum68a

/-! ### 1. Exact `Nat` / `Int` Floor, Ceil, and Binary Power Soundness -/

lemma nat_div_le_real_div (a b : Nat) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    rw [le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self a b

lemma real_div_le_divCeil (a : Nat) {b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : Nat) : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_pos]
  unfold divCeil
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod := Nat.div_add_mod (a + b - 1) b
    have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h1

lemma iFloorDiv_le_real_div (a : Int) {b : Nat} (hb : 0 < b) :
    ((iFloorDiv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [le_div_iff₀ hb_pos]
  unfold iFloorDiv
  have hbI : (b : Int) ≠ 0 := Int.natCast_ne_zero.mpr hb.ne'
  have h1 : (a / (b : Int)) * (b : Int) ≤ a := Int.ediv_mul_le a hbI
  exact_mod_cast h1

lemma scale_mul_floor_le {sc a b : Nat} {x y : ℝ} (hsc : 0 < sc)
    (hx : (a : ℝ) / (sc : ℝ) ≤ x) (hy : (b : ℝ) / (sc : ℝ) ≤ y) :
    (((a * b) / sc : Nat) : ℝ) / (sc : ℝ) ≤ x * y := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / (sc : ℝ) := by positivity
  have hb0 : (0 : ℝ) ≤ (b : ℝ) / (sc : ℝ) := by positivity
  calc (((a * b) / sc : Nat) : ℝ) / (sc : ℝ)
      ≤ (((a * b : Nat) : ℝ) / (sc : ℝ)) / (sc : ℝ) :=
        div_le_div_of_nonneg_right (nat_div_le_real_div (a * b) sc) hscR.le
    _ = ((a : ℝ) / (sc : ℝ)) * ((b : ℝ) / (sc : ℝ)) := by push_cast; ring
    _ ≤ x * y := mul_le_mul hx hy hb0 (ha0.trans hx)

lemma scale_mul_le_ceil {sc a b : Nat} {x y : ℝ} (hsc : 0 < sc)
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (sc : ℝ)) (hy : y ≤ (b : ℝ) / (sc : ℝ)) :
    x * y ≤ ((divCeil (a * b) sc : Nat) : ℝ) / (sc : ℝ) := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  calc x * y
      ≤ ((a : ℝ) / (sc : ℝ)) * ((b : ℝ) / (sc : ℝ)) :=
        mul_le_mul hx hy hy0 (hx0.trans hx)
    _ = (((a * b : Nat) : ℝ) / (sc : ℝ)) / (sc : ℝ) := by push_cast; ring
    _ ≤ ((divCeil (a * b) sc : Nat) : ℝ) / (sc : ℝ) :=
        div_le_div_of_nonneg_right (real_div_le_divCeil (a * b) hsc) hscR.le

theorem powBoundsFuel_sound (fuel : Nat) :
    ∀ {sc bLo bHi n rLo rHi : Nat} {x acc : ℝ},
      0 < sc → n < 2 ^ fuel → 0 ≤ x → 0 ≤ acc →
      (bLo : ℝ) / (sc : ℝ) ≤ x → x ≤ (bHi : ℝ) / (sc : ℝ) →
      (rLo : ℝ) / (sc : ℝ) ≤ acc → acc ≤ (rHi : ℝ) / (sc : ℝ) →
      ((powBoundsFuel fuel sc bLo bHi n rLo rHi).1 : ℝ) / (sc : ℝ) ≤ acc * x ^ n ∧
      acc * x ^ n ≤ ((powBoundsFuel fuel sc bLo bHi n rLo rHi).2 : ℝ) / (sc : ℝ) := by
  induction fuel with
  | zero =>
    intro sc bLo bHi n rLo rHi x acc _ hn _ _ _ _ hrLo hrHi
    have hn0 : n = 0 := by omega
    subst hn0; simpa [powBoundsFuel] using And.intro hrLo hrHi
  | succ f ih =>
    intro sc bLo bHi n rLo rHi x acc hsc hn hx0 hacc0 hbLo hbHi hrLo hrHi
    unfold powBoundsFuel
    by_cases hn0 : n = 0
    · subst hn0; simpa using And.intro hrLo hrHi
    simp only [beq_iff_eq, hn0, ↓reduceIte]
    set rLo' := if n % 2 = 1 then (rLo * bLo) / sc else rLo
    set rHi' := if n % 2 = 1 then divCeil (rHi * bHi) sc else rHi
    set acc' := if n % 2 = 1 then acc * x else acc
    have hacc'0 : 0 ≤ acc' := by dsimp only [acc']; split_ifs <;> positivity
    have hrLo' : (rLo' : ℝ) / (sc : ℝ) ≤ acc' := by
      dsimp only [rLo', acc']
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]; exact scale_mul_floor_le hsc hrLo hbLo
      · simp only [hodd, ↓reduceIte]; exact hrLo
    have hrHi' : acc' ≤ (rHi' : ℝ) / (sc : ℝ) := by
      dsimp only [rHi', acc']
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]; exact scale_mul_le_ceil hsc hacc0 hx0 hrHi hbHi
      · simp only [hodd, ↓reduceIte]; exact hrHi
    have hpow_eq : acc * x ^ n = acc' * (x * x) ^ (n / 2) := by
      dsimp only [acc']
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      by_cases hodd : n % 2 = 1
      · simp only [hodd, ↓reduceIte]
        conv_lhs => rw [hdiv, hodd, pow_add, pow_one, pow_mul]
        rw [sq]; ring
      · have hev : n % 2 = 0 := by omega
        simp only [hodd, ↓reduceIte]
        conv_lhs => rw [hdiv, hev, add_zero, pow_mul]
        rw [sq]
    by_cases hn'0 : n / 2 = 0
    · simp only [hn'0, ↓reduceIte]; rw [hpow_eq, hn'0, pow_zero, mul_one]; exact ⟨hrLo', hrHi'⟩
    · simp only [hn'0, ↓reduceIte]; rw [hpow_eq]
      have hn'_lt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ']
        omega
      exact ih hsc hn'_lt (mul_nonneg hx0 hx0) hacc'0
        (scale_mul_floor_le hsc hbLo hbLo)
        (scale_mul_le_ceil hsc hx0 hx0 hbHi hbHi)
        hrLo' hrHi'

theorem powBounds_sound {sc bLo bHi n : Nat} {x : ℝ}
    (hsc : 0 < sc) (hn : n < 2 ^ 24) (hx0 : 0 ≤ x)
    (hbLo : (bLo : ℝ) / (sc : ℝ) ≤ x) (hbHi : x ≤ (bHi : ℝ) / (sc : ℝ)) :
    ((powBounds sc bLo bHi n).1 : ℝ) / (sc : ℝ) ≤ x ^ n ∧
    x ^ n ≤ ((powBounds sc bLo bHi n).2 : ℝ) / (sc : ℝ) := by
  have hsc0 : (sc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsc.ne'
  have h := powBoundsFuel_sound 24 hsc hn hx0 zero_le_one hbLo hbHi
    (by rw [div_self hsc0]) (by rw [div_self hsc0])
  simpa [powBounds] using h

/-! ### 2. `phiBounds` Soundness -/

lemma phiBoundsAux_sound {qNum qDen sc : Nat} (hq_pos : 0 < qNum) (hq_lt : qNum < qDen)
    (hsc : 0 < sc) :
    ∀ (N : Nat) {pLo pHi xqLo xqHi : Nat} {P xq : ℝ},
      0 ≤ P → 0 ≤ xq → xq < 1 →
      (pLo : ℝ) / (sc : ℝ) ≤ P → P ≤ (pHi : ℝ) / (sc : ℝ) →
      (xqLo : ℝ) / (sc : ℝ) ≤ xq → xq ≤ (xqHi : ℝ) / (sc : ℝ) →
      let q : ℝ := (qNum : ℝ) / (qDen : ℝ)
      let res := phiBoundsAux qNum qDen sc N pLo pHi xqLo xqHi
      (res.1 : ℝ) / (sc : ℝ) ≤ P * phiInf q xq ∧
      P * phiInf q xq ≤ (res.2 : ℝ) / (sc : ℝ) := by
  set q : ℝ := (qNum : ℝ) / (qDen : ℝ)
  have hqD_pos : (0 : ℝ) < (qDen : ℝ) := Nat.cast_pos.mpr (hq_pos.trans hq_lt)
  have hq0 : 0 < q := div_pos (Nat.cast_pos.mpr hq_pos) hqD_pos
  have hq1 : q < 1 := (div_lt_one hqD_pos).mpr (Nat.cast_lt.mpr hq_lt)
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  intro N
  induction N with
  | zero =>
    intro pLo pHi xqLo xqHi P xq hP0 hxq0 hxq1 hpLo hpHi _ hxqHi
    unfold phiBoundsAux
    have henc := phiInf_enclosure hq0.le hq1 hxq0 hxq1 0
    simp only [Finset.prod_range_zero, pow_zero, mul_one, one_mul] at henc
    constructor
    · by_cases h1 : sc ≤ xqHi
      · simp only [h1, ↓reduceIte, Nat.cast_zero, zero_div]
        exact mul_nonneg hP0 (phiInf_pos hq0.le hq1 hxq0 hxq1).le
      · set epsHi := divCeil (2 * xqHi * qDen * sc) ((sc - xqHi) * (qDen - qNum))
        by_cases h2 : sc ≤ epsHi
        · simp only [h1, h2, ↓reduceIte, Nat.cast_zero, zero_div]
          exact mul_nonneg hP0 (phiInf_pos hq0.le hq1 hxq0 hxq1).le
        · simp only [h1, h2, ↓reduceIte]
          have hxqHi_lt : (xqHi : ℝ) / (sc : ℝ) < 1 := by
            rw [div_lt_one hscR]; exact Nat.cast_lt.mpr (lt_of_not_ge h1)
          have h1m_pos : 0 < 1 - (xqHi : ℝ) / (sc : ℝ) := by linarith
          have h1mq_pos : 0 < 1 - q := by linarith
          have hε_le : 2 * xq / ((1 - xq) * (1 - q)) ≤ (epsHi : ℝ) / (sc : ℝ) := by
            have hden_pos : 0 < (sc - xqHi) * (qDen - qNum) :=
              Nat.mul_pos (Nat.sub_pos_of_lt (lt_of_not_ge h1)) (Nat.sub_pos_of_lt hq_lt)
            have hstep1 : 2 * xq / ((1 - xq) * (1 - q)) ≤
                2 * ((xqHi : ℝ) / (sc : ℝ)) / ((1 - (xqHi : ℝ) / (sc : ℝ)) * (1 - q)) := by
              have h1' : 1 - (xqHi : ℝ) / (sc : ℝ) ≤ 1 - xq := by linarith
              exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
            have hstep2 : 2 * ((xqHi : ℝ) / (sc : ℝ)) / ((1 - (xqHi : ℝ) / (sc : ℝ)) * (1 - q)) =
                ((2 * xqHi * qDen * sc : Nat) : ℝ) / (((sc - xqHi) * (qDen - qNum) : Nat) : ℝ) / (sc : ℝ) := by
              have hsub1 : ((sc - xqHi : Nat) : ℝ) = (sc : ℝ) - (xqHi : ℝ) :=
                Nat.cast_sub (le_of_lt (lt_of_not_ge h1))
              have hsub2 : ((qDen - qNum : Nat) : ℝ) = (qDen : ℝ) - (qNum : ℝ) :=
                Nat.cast_sub hq_lt.le
              rw [Nat.cast_mul (sc - xqHi), hsub1, hsub2]
              dsimp only [q]
              push_cast
              field_simp [hscR.ne', hqD_pos.ne', h1m_pos.ne',
                show (sc : ℝ) - (xqHi : ℝ) ≠ 0 by linarith [Nat.cast_lt (α := ℝ).mpr (lt_of_not_ge h1)],
                show (qDen : ℝ) - (qNum : ℝ) ≠ 0 by linarith [Nat.cast_lt (α := ℝ).mpr hq_lt]]
            rw [hstep2] at hstep1
            exact hstep1.trans (div_le_div_of_nonneg_right (real_div_le_divCeil _ hden_pos) hscR.le)
          have heps_lt : epsHi < sc := lt_of_not_ge h2
          have hexp_ge : 1 - (epsHi : ℝ) / (sc : ℝ) ≤ Real.exp (-(2 * xq / ((1 - xq) * (1 - q)))) := by
            have := Real.add_one_le_exp (-(2 * xq / ((1 - xq) * (1 - q))))
            linarith
          have hfac_eq : ((sc - epsHi : Nat) : ℝ) / (sc : ℝ) = 1 - (epsHi : ℝ) / (sc : ℝ) := by
            rw [Nat.cast_sub heps_lt.le]; field_simp [hscR.ne']
          calc (((pLo * (sc - epsHi)) / sc : Nat) : ℝ) / (sc : ℝ)
              ≤ (((pLo * (sc - epsHi) : Nat) : ℝ) / (sc : ℝ)) / (sc : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hscR.le
            _ = ((pLo : ℝ) / (sc : ℝ)) * (((sc - epsHi : Nat) : ℝ) / (sc : ℝ)) := by
                push_cast; ring
            _ = ((pLo : ℝ) / (sc : ℝ)) * (1 - (epsHi : ℝ) / (sc : ℝ)) := by rw [hfac_eq]
            _ ≤ P * Real.exp (-(2 * xq / ((1 - xq) * (1 - q)))) :=
                mul_le_mul hpLo hexp_ge (by rw [← hfac_eq]; positivity) hP0
            _ ≤ P * phiInf q xq := mul_le_mul_of_nonneg_left henc.1 hP0
    · dsimp only
      split_ifs <;> exact (mul_le_of_le_one_right hP0 henc.2).trans hpHi
  | succ n ih =>
    intro pLo pHi xqLo xqHi P xq hP0 hxq0 hxq1 hpLo hpHi hxqLo hxqHi
    unfold phiBoundsAux
    -- Split phiInf q xq = ((1 - xq)/(1 + xq)) * phiInf q (xq * q)
    have hsplit : phiInf q xq = ((1 - xq) / (1 + xq)) * phiInf q (xq * q) := by
      have hlim := phiInf_tendsto_partial hq0.le hq1 hxq0
      have hlim1 := hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
        Filter.Tendsto (fun n : ℕ => n + 1) Filter.atTop Filter.atTop)
      have hlim2 := (phiInf_tendsto_partial hq0.le hq1 (mul_nonneg hxq0 hq0.le)).const_mul ((1 - xq) / (1 + xq))
      refine tendsto_nhds_unique hlim1 (hlim2.congr fun M => ?_)
      dsimp only [Function.comp_def]
      rw [Finset.prod_range_succ']; simp only [pow_zero, mul_one]; rw [mul_comm]; congr 1
      refine Finset.prod_congr rfl fun k _ => by ring
    set f : ℝ := (1 - xq) / (1 + xq)
    have hf_pos : 0 < f := div_pos (by linarith) (by linarith)
    have hfLo : (((sc - xqHi) * sc) / (sc + xqHi) : Nat) / (sc : ℝ) ≤ f := by
      by_cases hge : sc ≤ xqHi
      · rw [Nat.sub_eq_zero_of_le hge, zero_mul, Nat.zero_div, Nat.cast_zero, zero_div]; exact hf_pos.le
      · have hlt : xqHi < sc := lt_of_not_ge hge
        have h1 : (((sc - xqHi) * sc) / (sc + xqHi) : Nat) / (sc : ℝ) ≤
            (((sc - xqHi) * sc : Nat) : ℝ) / ((sc + xqHi : Nat) : ℝ) / (sc : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hscR.le
        refine h1.trans ?_
        rw [Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_add]
        have hden : 0 < (sc : ℝ) + (xqHi : ℝ) := by positivity
        dsimp only [f]
        have h2 : ((sc : ℝ) - (xqHi : ℝ)) * (sc : ℝ) / ((sc : ℝ) + (xqHi : ℝ)) / (sc : ℝ) =
            (1 - (xqHi : ℝ) / (sc : ℝ)) / (1 + (xqHi : ℝ) / (sc : ℝ)) := by
          field_simp [hscR.ne', hden.ne']
        rw [h2, div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith
    have hfHi : f ≤ ((divCeil ((sc - xqLo) * sc) (sc + xqLo) : Nat) : ℝ) / (sc : ℝ) := by
      have hxqLo_le : (xqLo : ℝ) ≤ (sc : ℝ) := by
        have := hxqLo.trans hxq1.le
        exact (div_le_one hscR).mp this |> fun h => by
          have := mul_le_mul_of_nonneg_right this hscR.le
          field_simp [hscR.ne'] at this; linarith
      have hxqLo_nat : xqLo ≤ sc := by exact_mod_cast hxqLo_le
      have h1 : (1 - (xqLo : ℝ) / (sc : ℝ)) / (1 + (xqLo : ℝ) / (sc : ℝ)) =
          (((sc - xqLo) * sc : Nat) : ℝ) / ((sc + xqLo : Nat) : ℝ) / (sc : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hxqLo_nat, Nat.cast_add]
        field_simp [hscR.ne', show (sc : ℝ) + (xqLo : ℝ) ≠ 0 by positivity]
      have hstep : f ≤ (1 - (xqLo : ℝ) / (sc : ℝ)) / (1 + (xqLo : ℝ) / (sc : ℝ)) := by
        dsimp only [f]; rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      exact (hstep.trans_eq h1).trans (div_le_div_of_nonneg_right (real_div_le_divCeil _ (by omega)) hscR.le)
    have hxq'Lo : (((xqLo * qNum) / qDen : Nat) : ℝ) / (sc : ℝ) ≤ xq * q := by
      calc (((xqLo * qNum) / qDen : Nat) : ℝ) / (sc : ℝ)
          ≤ (((xqLo * qNum : Nat) : ℝ) / (qDen : ℝ)) / (sc : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hscR.le
        _ = ((xqLo : ℝ) / (sc : ℝ)) * q := by dsimp only [q]; push_cast; ring
        _ ≤ xq * q := mul_le_mul_of_nonneg_right hxqLo hq0.le
    have hxq'Hi : xq * q ≤ ((divCeil (xqHi * qNum) qDen : Nat) : ℝ) / (sc : ℝ) := by
      calc xq * q ≤ ((xqHi : ℝ) / (sc : ℝ)) * q := mul_le_mul_of_nonneg_right hxqHi hq0.le
        _ = (((xqHi * qNum : Nat) : ℝ) / (qDen : ℝ)) / (sc : ℝ) := by dsimp only [q]; push_cast; ring
        _ ≤ ((divCeil (xqHi * qNum) qDen : Nat) : ℝ) / (sc : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_divCeil _ (hq_pos.trans hq_lt)) hscR.le
    have hrec := ih (P := P * f) (xq := xq * q)
      (mul_nonneg hP0 hf_pos.le) (mul_nonneg hxq0 hq0.le) (by nlinarith)
      (scale_mul_floor_le hsc hpLo hfLo)
      (scale_mul_le_ceil hsc hP0 hf_pos.le hpHi hfHi)
      hxq'Lo hxq'Hi
    dsimp only at hrec ⊢; rw [hsplit, ← mul_assoc]; exact hrec

theorem phiBounds_sound {qNum qDen N sc xNum xDen : Nat}
    (hq_pos : 0 < qNum) (hq_lt : qNum < qDen) (hsc : 0 < sc)
    (hx_pos : 0 < xDen) (hx_lt : xNum < xDen) :
    let q : ℝ := (qNum : ℝ) / (qDen : ℝ)
    let x : ℝ := (xNum : ℝ) / (xDen : ℝ)
    let res := phiBounds qNum qDen N sc xNum xDen
    (res.1 : ℝ) / (sc : ℝ) ≤ phiInf q x ∧ phiInf q x ≤ (res.2 : ℝ) / (sc : ℝ) := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  have hxDR : (0 : ℝ) < (xDen : ℝ) := Nat.cast_pos.mpr hx_pos
  have hxLo : (((xNum * sc) / xDen : Nat) : ℝ) / (sc : ℝ) ≤ (xNum : ℝ) / (xDen : ℝ) := by
    calc (((xNum * sc) / xDen : Nat) : ℝ) / (sc : ℝ)
        ≤ (((xNum * sc : Nat) : ℝ) / (xDen : ℝ)) / (sc : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hscR.le
      _ = (xNum : ℝ) / (xDen : ℝ) := by push_cast; field_simp [hscR.ne', hxDR.ne']
  have hxHi : (xNum : ℝ) / (xDen : ℝ) ≤ ((divCeil (xNum * sc) xDen : Nat) : ℝ) / (sc : ℝ) := by
    calc (xNum : ℝ) / (xDen : ℝ)
        = (((xNum * sc : Nat) : ℝ) / (xDen : ℝ)) / (sc : ℝ) := by push_cast; field_simp [hscR.ne', hxDR.ne']
      _ ≤ ((divCeil (xNum * sc) xDen : Nat) : ℝ) / (sc : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ hx_pos) hscR.le
  have h := phiBoundsAux_sound hq_pos hq_lt hsc N (P := 1) (xq := (xNum : ℝ) / (xDen : ℝ)) zero_le_one (by positivity)
    ((div_lt_one hxDR).mpr (Nat.cast_lt.mpr hx_lt))
    (by rw [div_self hscR.ne']) (by rw [div_self hscR.ne']) hxLo hxHi
  simpa [phiBounds] using h

/-! ### 3. `expNegStepBounds` & `checkLogBounds` Soundness -/

lemma expNegStepBounds_sound {sc xLo xHi : Nat} {x : ℝ}
    (hsc : 0 < sc) (h2x : 2 * xHi ≤ sc)
    (hxLo : (xLo : ℝ) / (sc : ℝ) ≤ x) (hxHi : x ≤ (xHi : ℝ) / (sc : ℝ)) :
    ((expNegStepBounds sc xLo xHi).1 : ℝ) / (sc : ℝ) ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ ((expNegStepBounds sc xLo xHi).2 : ℝ) / (sc : ℝ) := by
  have hscR : (0 : ℝ) < (sc : ℝ) := Nat.cast_pos.mpr hsc
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg _) hscR.le).trans hxLo
  have hx_le1 : x ≤ 1 := by
    have : (xHi : ℝ) / (sc : ℝ) ≤ 1 := by rw [div_le_one hscR]; exact_mod_cast (by omega : xHi ≤ sc)
    linarith
  unfold expNegStepBounds
  dsimp only
  have hlo2 : (((xLo * xLo) / sc : Nat) : ℝ) / (sc : ℝ) ≤ x ^ 2 := by
    simpa [sq] using scale_mul_floor_le hsc hxLo hxLo
  have hhi2 : x ^ 2 ≤ ((divCeil (xHi * xHi) sc : Nat) : ℝ) / (sc : ℝ) := by
    simpa [sq] using scale_mul_le_ceil hsc hx0 hx0 hxHi hxHi
  set xLo2 := (xLo * xLo) / sc; set xHi2 := divCeil (xHi * xHi) sc
  have hlo3 : (((xLo2 * xLo) / sc : Nat) : ℝ) / (sc : ℝ) ≤ x ^ 3 := by
    simpa [pow_succ] using scale_mul_floor_le hsc hlo2 hxLo
  have hhi3 : x ^ 3 ≤ ((divCeil (xHi2 * xHi) sc : Nat) : ℝ) / (sc : ℝ) := by
    simpa [pow_succ] using scale_mul_le_ceil hsc (by positivity) hx0 hhi2 hxHi
  set xLo3 := (xLo2 * xLo) / sc; set xHi3 := divCeil (xHi2 * xHi) sc
  have hlo4 : (((xLo3 * xLo) / sc : Nat) : ℝ) / (sc : ℝ) ≤ x ^ 4 := by
    simpa [pow_succ] using scale_mul_floor_le hsc hlo3 hxLo
  have hhi4 : x ^ 4 ≤ ((divCeil (xHi3 * xHi) sc : Nat) : ℝ) / (sc : ℝ) := by
    simpa [pow_succ] using scale_mul_le_ceil hsc (by positivity) hx0 hhi3 hxHi
  set xLo4 := (xLo3 * xLo) / sc; set xHi4 := divCeil (xHi3 * xHi) sc
  have hlo5 : (((xLo4 * xLo) / sc : Nat) : ℝ) / (sc : ℝ) ≤ x ^ 5 := by
    simpa [pow_succ] using scale_mul_floor_le hsc hlo4 hxLo
  have hhi5 : x ^ 5 ≤ ((divCeil (xHi4 * xHi) sc : Nat) : ℝ) / (sc : ℝ) := by
    simpa [pow_succ] using scale_mul_le_ceil hsc (by positivity) hx0 hhi4 hxHi
  set xLo5 := (xLo4 * xLo) / sc; set xHi5 := divCeil (xHi4 * xHi) sc
  have hhi6 : x ^ 6 ≤ ((divCeil (xHi5 * xHi) sc : Nat) : ℝ) / (sc : ℝ) := by
    simpa [pow_succ] using scale_mul_le_ceil hsc (by positivity) hx0 hhi5 hxHi
  set xHi6 := divCeil (xHi5 * xHi) sc
  have hdiv_lo : ∀ (a d : Nat) (y : ℝ), (a : ℝ) / (sc : ℝ) ≤ y → ((a / d : Nat) : ℝ) / (sc : ℝ) ≤ y / (d : ℝ) := by
    intro a d y hy
    calc ((a / d : Nat) : ℝ) / (sc : ℝ)
        ≤ ((a : ℝ) / (d : ℝ)) / (sc : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div a d) hscR.le
      _ = ((a : ℝ) / (sc : ℝ)) / (d : ℝ) := by ring
      _ ≤ y / (d : ℝ) := div_le_div_of_nonneg_right hy (Nat.cast_nonneg d)
  have hdiv_hi : ∀ (a d : Nat) (y : ℝ), 0 < d → y ≤ (a : ℝ) / (sc : ℝ) →
      y / (d : ℝ) ≤ ((divCeil a d : Nat) : ℝ) / (sc : ℝ) := by
    intro a d y hd hy
    calc y / (d : ℝ) ≤ ((a : ℝ) / (sc : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right hy (Nat.cast_nonneg d)
      _ = ((a : ℝ) / (d : ℝ)) / (sc : ℝ) := by ring
      _ ≤ ((divCeil a d : Nat) : ℝ) / (sc : ℝ) := div_le_div_of_nonneg_right (real_div_le_divCeil a hd) hscR.le
  constructor
  · split_ifs with hle
    · rw [Nat.cast_sub hle]
      have hpos : ((sc + xLo2 / 2 + xLo4 / 24 : Nat) : ℝ) / (sc : ℝ) ≤ 1 + x ^ 2 / 2 + x ^ 4 / 24 := by
        push_cast; rw [add_div, add_div, div_self hscR.ne']
        linarith [hdiv_lo xLo2 2 (x ^ 2) hlo2, hdiv_lo xLo4 24 (x ^ 4) hlo4]
      have hneg : x + x ^ 3 / 6 + x ^ 5 / 120 ≤
          ((xHi + divCeil xHi3 6 + divCeil xHi5 120 : Nat) : ℝ) / (sc : ℝ) := by
        push_cast; rw [add_div, add_div]
        linarith [hdiv_hi xHi3 6 (x ^ 3) (by norm_num) hhi3, hdiv_hi xHi5 120 (x ^ 5) (by norm_num) hhi5]
      have ht := exp_neg_ge_taylor5 hx0
      rw [sub_div]; linarith
    · simp only [Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  · split_ifs with hle
    · rw [Nat.cast_sub hle]
      have hpos : 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 ≤
          ((sc + divCeil xHi2 2 + divCeil xHi4 24 + divCeil xHi6 720 : Nat) : ℝ) / (sc : ℝ) := by
        push_cast; rw [add_div, add_div, add_div, div_self hscR.ne']
        linarith [hdiv_hi xHi2 2 (x ^ 2) (by norm_num) hhi2, hdiv_hi xHi4 24 (x ^ 4) (by norm_num) hhi4,
          hdiv_hi xHi6 720 (x ^ 6) (by norm_num) hhi6]
      have hneg : ((xLo + xLo3 / 6 + xLo5 / 120 : Nat) : ℝ) / (sc : ℝ) ≤ x + x ^ 3 / 6 + x ^ 5 / 120 := by
        push_cast; rw [add_div, add_div]
        linarith [hdiv_lo xLo3 6 (x ^ 3) hlo3, hdiv_lo xLo5 120 (x ^ 5) hlo5]
      have ht := exp_neg_le_taylor6 hx0
      rw [sub_div]; linarith
    · exfalso
      have ht := exp_neg_le_taylor6 hx0
      have hpos : 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 ≤
          ((sc + divCeil xHi2 2 + divCeil xHi4 24 + divCeil xHi6 720 : Nat) : ℝ) / (sc : ℝ) := by
        push_cast; rw [add_div, add_div, add_div, div_self hscR.ne']
        linarith [hdiv_hi xHi2 2 (x ^ 2) (by norm_num) hhi2, hdiv_hi xHi4 24 (x ^ 4) (by norm_num) hhi4,
          hdiv_hi xHi6 720 (x ^ 6) (by norm_num) hhi6]
      have hneg : ((xLo + xLo3 / 6 + xLo5 / 120 : Nat) : ℝ) / (sc : ℝ) ≤ x + x ^ 3 / 6 + x ^ 5 / 120 := by
        push_cast; rw [add_div, add_div]
        linarith [hdiv_lo xLo3 6 (x ^ 3) hlo3, hdiv_lo xLo5 120 (x ^ 5) hlo5]
      have hlt : ((sc + divCeil xHi2 2 + divCeil xHi4 24 + divCeil xHi6 720 : Nat) : ℝ) / (sc : ℝ) <
          ((xLo + xLo3 / 6 + xLo5 / 120 : Nat) : ℝ) / (sc : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.mpr (lt_of_not_ge hle)) hscR
      linarith [Real.exp_pos (-x)]

theorem checkLogBounds_sound {num den nlLo nlHi : Nat} (hden : 0 < den)
    (hok : checkLogBounds num den nlLo nlHi = true) :
    nlLo ≤ nlHi ∧
    Real.exp (-((nlHi : ℝ) / (certLogScale : ℝ))) ≤ (num : ℝ) / (den : ℝ) ∧
    (num : ℝ) / (den : ℝ) ≤ Real.exp (-((nlLo : ℝ) / (certLogScale : ℝ))) := by
  have hLR : (0 : ℝ) < (certLogScale : ℝ) := by unfold certLogScale; norm_num
  have hLpos : 0 < certLogScale := by unfold certLogScale; norm_num
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  unfold checkLogBounds at hok
  dsimp only at hok
  split_ifs at hok with h2s
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hnl_le, heH_ok⟩, heL_ok⟩ := hok
  have h2s' : 2 * divCeil nlHi 4 ≤ certLogScale := of_decide_eq_true h2s
  have hhi_step := expNegStepBounds_sound hLpos h2s'
    (x := (nlHi : ℝ) / (4 * (certLogScale : ℝ)))
    (by
      calc ((nlHi / 4 : Nat) : ℝ) / (certLogScale : ℝ)
          ≤ ((nlHi : ℝ) / 4) / (certLogScale : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div nlHi 4) hLR.le
        _ = _ := by ring)
    (by
      calc (nlHi : ℝ) / (4 * (certLogScale : ℝ)) = ((nlHi : ℝ) / 4) / (certLogScale : ℝ) := by ring
        _ ≤ ((divCeil nlHi 4 : Nat) : ℝ) / (certLogScale : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_divCeil nlHi (by norm_num)) hLR.le)
  have h2s_lo : 2 * divCeil nlLo 4 ≤ certLogScale := by
    have : divCeil nlLo 4 ≤ divCeil nlHi 4 := by unfold divCeil; omega
    omega
  have hlo_step := expNegStepBounds_sound hLpos h2s_lo
    (x := (nlLo : ℝ) / (4 * (certLogScale : ℝ)))
    (by
      calc ((nlLo / 4 : Nat) : ℝ) / (certLogScale : ℝ)
          ≤ ((nlLo : ℝ) / 4) / (certLogScale : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div nlLo 4) hLR.le
        _ = _ := by ring)
    (by
      calc (nlLo : ℝ) / (4 * (certLogScale : ℝ)) = ((nlLo : ℝ) / 4) / (certLogScale : ℝ) := by ring
        _ ≤ ((divCeil nlLo 4 : Nat) : ℝ) / (certLogScale : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_divCeil nlLo (by norm_num)) hLR.le)
  set eH := (expNegStepBounds certLogScale (nlHi / 4) (divCeil nlHi 4)).2
  set eL := (expNegStepBounds certLogScale (nlLo / 4) (divCeil nlLo 4)).1
  have hEH2 := scale_mul_le_ceil hLpos (Real.exp_pos _).le (Real.exp_pos _).le hhi_step.2 hhi_step.2
  have hEH4 := scale_mul_le_ceil hLpos (by positivity) (by positivity) hEH2 hEH2
  have hEL2 := scale_mul_floor_le hLpos hlo_step.1 hlo_step.1
  have hEL4 := scale_mul_floor_le hLpos hEL2 hEL2
  have hexp_hi : Real.exp (-((nlHi : ℝ) / (certLogScale : ℝ))) =
      (Real.exp (-((nlHi : ℝ) / (4 * (certLogScale : ℝ)))) *
       Real.exp (-((nlHi : ℝ) / (4 * (certLogScale : ℝ))))) *
      (Real.exp (-((nlHi : ℝ) / (4 * (certLogScale : ℝ)))) *
       Real.exp (-((nlHi : ℝ) / (4 * (certLogScale : ℝ))))) := by
    simp only [← Real.exp_add]; congr 1; ring
  have hexp_lo : Real.exp (-((nlLo : ℝ) / (certLogScale : ℝ))) =
      (Real.exp (-((nlLo : ℝ) / (4 * (certLogScale : ℝ)))) *
       Real.exp (-((nlLo : ℝ) / (4 * (certLogScale : ℝ))))) *
      (Real.exp (-((nlLo : ℝ) / (4 * (certLogScale : ℝ)))) *
       Real.exp (-((nlLo : ℝ) / (4 * (certLogScale : ℝ))))) := by
    simp only [← Real.exp_add]; congr 1; ring
  refine ⟨hnl_le, ?_, ?_⟩
  · rw [hexp_hi]
    refine hEH4.trans ?_
    rw [div_le_div_iff₀ hLR hdenR]; exact_mod_cast heH_ok
  · rw [hexp_lo]
    refine le_trans ?_ hEL4
    rw [div_le_div_iff₀ hdenR hLR]; exact_mod_cast heL_ok

/-! ### 4. Global Geometry, Radial Atoms, and `R` Log Soundness -/

theorem certGlobalGeom_sound :
    let c : ℝ := (certCNum : ℝ) / (certCDen : ℝ)
    let R : ℝ := (certRNum : ℝ) / (certRDen : ℝ)
    let κR := (phiInf (c ^ 2) c ^ 2 / 2) * phiInf (c ^ 2) (c ^ 2 * R) * phiInf (c ^ 2) (c ^ 2 / R)
    let γR := 2 * κR / (1 + κR * (1 - R))
    0 < c ∧ c < 1 ∧ c ^ 2 < R ∧ R < 1 ∧
    (certKappaLo : ℝ) / (certScale : ℝ) ≤ phiInf (c ^ 2) c ^ 2 ∧
    0 < (certGammaNum : ℝ) / (certGammaDen : ℝ) ∧
    (certGammaNum : ℝ) / (certGammaDen : ℝ) < 1 ∧
    (certGammaNum : ℝ) / (certGammaDen : ℝ) ≤ γR := by
  have h := certGlobalGeom_valid
  unfold checkGlobalGeom at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hqN_eq, hqD_eq⟩, hcN0⟩, hcN_lt⟩, hqR_lt⟩, hRN_lt⟩, hkLo_ok⟩, hgR_ok⟩, hgN0⟩, hgN_lt⟩ := h
  set S := certScale
  have hS_pos : 0 < S := by unfold S certScale; norm_num
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hcDR : (0 : ℝ) < (certCDen : ℝ) := Nat.cast_pos.mpr (hcN0.trans hcN_lt)
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr (by rw [← hqD_eq]; exact Nat.mul_pos (hcN0.trans hcN_lt) (hcN0.trans hcN_lt))
  have hgDR : (0 : ℝ) < (certGammaDen : ℝ) := Nat.cast_pos.mpr (hgN0.trans hgN_lt)
  set c : ℝ := (certCNum : ℝ) / (certCDen : ℝ)
  set R : ℝ := (certRNum : ℝ) / (certRDen : ℝ)
  have hq_eq : c ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) := by
    dsimp only [c]; rw [div_pow, sq, sq]; rw [← hqN_eq, ← hqD_eq]; push_cast; rfl
  have hc0 : 0 < c := div_pos (Nat.cast_pos.mpr hcN0) hcDR
  have hc1 : c < 1 := (div_lt_one hcDR).mpr (Nat.cast_lt.mpr hcN_lt)
  have hqR : c ^ 2 < R := by
    rw [hq_eq]; dsimp only [R]; rw [div_lt_div_iff₀ hqDR hRDR]; exact_mod_cast hqR_lt
  have hR1 : R < 1 := (div_lt_one hRDR).mpr (Nat.cast_lt.mpr hRN_lt)
  have hqN_pos : 0 < certQNum := by rw [← hqN_eq]; exact Nat.mul_pos hcN0 hcN0
  have hqN_lt : certQNum < certQDen := by
    rw [← hqN_eq, ← hqD_eq]; exact Nat.mul_lt_mul_of_lt_of_lt hcN_lt hcN_lt
  have hpc := phiBounds_sound (N := certPhiN) hqN_pos hqN_lt hS_pos (hcN0.trans hcN_lt) hcN_lt
  have hκ_ge : (certKappaLo : ℝ) / (S : ℝ) ≤ phiInf (c ^ 2) c ^ 2 := by
    have hpLo' : ((phiBounds certQNum certQDen certPhiN S certCNum certCDen).1 : ℝ) / (S : ℝ) ≤
        phiInf (c ^ 2) c := by rw [hq_eq]; exact hpc.1
    have hpHi' : phiInf (c ^ 2) c ≤
        ((phiBounds certQNum certQDen certPhiN S certCNum certCDen).2 : ℝ) / (S : ℝ) := by
      rw [hq_eq]; exact hpc.2
    have h1 := scale_mul_floor_le hS_pos hpLo' hpLo'
    have h1' : ((((phiBounds certQNum certQDen certPhiN S certCNum certCDen).1 *
        (phiBounds certQNum certQDen certPhiN S certCNum certCDen).1) / S : Nat) : ℝ) / (S : ℝ) ≤
        phiInf (c ^ 2) c ^ 2 := by simpa only [sq] using h1
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hkLo_ok) hSR.le).trans h1'
  have hRN0 : 0 < certRNum := by unfold certRNum; norm_num
  have hp1 := phiBounds_sound (N := certPhiN) hqN_pos hqN_lt hS_pos
    (Nat.mul_pos (by rw [← hqD_eq]; exact Nat.mul_pos (hcN0.trans hcN_lt) (hcN0.trans hcN_lt)) (by omega))
    (Nat.mul_lt_mul_of_lt_of_lt hqN_lt hRN_lt)
  have hp2 := phiBounds_sound (N := certPhiN) (xNum := certQNum * certRDen) (xDen := certQDen * certRNum)
    hqN_pos hqN_lt hS_pos
    (Nat.mul_pos (hqN_pos.trans hqN_lt) hRN0)
    (by rw [mul_comm certQDen certRNum]; exact hqR_lt)
  set pR1Lo := (phiBounds certQNum certQDen certPhiN S (certQNum * certRNum) (certQDen * certRDen)).1
  set pR2Lo := (phiBounds certQNum certQDen certPhiN S (certQNum * certRDen) (certQDen * certRNum)).1
  have hp1_le : (pR1Lo : ℝ) / (S : ℝ) ≤ phiInf (c ^ 2) (c ^ 2 * R) := by
    have h := hp1.1
    have heq : ((certQNum * certRNum : Nat) : ℝ) / ((certQDen * certRDen : Nat) : ℝ) = c ^ 2 * R := by
      rw [hq_eq]; dsimp only [R]; push_cast; ring
    rw [heq, ← hq_eq] at h; exact h
  have hp2_le : (pR2Lo : ℝ) / (S : ℝ) ≤ phiInf (c ^ 2) (c ^ 2 / R) := by
    have h := hp2.1
    have heq : ((certQNum * certRDen : Nat) : ℝ) / ((certQDen * certRNum : Nat) : ℝ) = c ^ 2 / R := by
      rw [hq_eq]; dsimp only [R]; push_cast
      field_simp [hqDR.ne', hRDR.ne', Nat.cast_ne_zero.mpr hRN0.ne']
    rw [heq, ← hq_eq] at h; exact h
  set kRLo := (((certKappaLo * pR1Lo) / (2 * S)) * pR2Lo) / S
  set κR := (phiInf (c ^ 2) c ^ 2 / 2) * phiInf (c ^ 2) (c ^ 2 * R) * phiInf (c ^ 2) (c ^ 2 / R)
  have hkR_ge : (kRLo : ℝ) / (S : ℝ) ≤ κR := by
    have hs1 : (((certKappaLo * pR1Lo) / (2 * S) : Nat) : ℝ) / (S : ℝ) ≤
        (phiInf (c ^ 2) c ^ 2 / 2) * phiInf (c ^ 2) (c ^ 2 * R) := by
      calc (((certKappaLo * pR1Lo) / (2 * S) : Nat) : ℝ) / (S : ℝ)
          ≤ (((certKappaLo * pR1Lo : Nat) : ℝ) / ((2 * S : Nat) : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = ((certKappaLo : ℝ) / (S : ℝ) / 2) * ((pR1Lo : ℝ) / (S : ℝ)) := by push_cast; ring
        _ ≤ (phiInf (c ^ 2) c ^ 2 / 2) * phiInf (c ^ 2) (c ^ 2 * R) :=
            mul_le_mul (div_le_div_of_nonneg_right hκ_ge (by norm_num)) hp1_le (by positivity)
              (div_nonneg (sq_nonneg _) (by norm_num))
    exact scale_mul_floor_le hS_pos hs1 hp2_le
  set gRLo := (2 * kRLo * certRDen * S) / (certRDen * S + kRLo * (certRDen - certRNum))
  have hgR_ge : (gRLo : ℝ) / (S : ℝ) ≤ 2 * κR / (1 + κR * (1 - R)) := by
    have hden_pos : 0 < certRDen * S + kRLo * (certRDen - certRNum) :=
      Nat.add_pos_left (Nat.mul_pos (by omega) hS_pos) _
    have hstep1 : (gRLo : ℝ) / (S : ℝ) ≤ 2 * ((kRLo : ℝ) / (S : ℝ)) / (1 + ((kRLo : ℝ) / (S : ℝ)) * (1 - R)) := by
      have h1 := div_le_div_of_nonneg_right (nat_div_le_real_div (2 * kRLo * certRDen * S)
        (certRDen * S + kRLo * (certRDen - certRNum))) hSR.le
      refine h1.trans_eq ?_
      have hsub : ((certRDen - certRNum : Nat) : ℝ) = (certRDen : ℝ) - (certRNum : ℝ) :=
        Nat.cast_sub hRN_lt.le
      dsimp only [R]; push_cast; rw [hsub]
      field_simp [hSR.ne', hRDR.ne',
        show (certRDen : ℝ) * (S : ℝ) + (kRLo : ℝ) * ((certRDen : ℝ) - (certRNum : ℝ)) ≠ 0 by
          have := Nat.cast_pos (α := ℝ).mpr hden_pos; push_cast at this; rw [hsub] at this; exact this.ne']
    have hstep2 : 2 * ((kRLo : ℝ) / (S : ℝ)) / (1 + ((kRLo : ℝ) / (S : ℝ)) * (1 - R)) ≤
        2 * κR / (1 + κR * (1 - R)) := by
      have hκR0 : 0 ≤ κR := (div_nonneg (Nat.cast_nonneg _) hSR.le).trans hkR_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact hstep1.trans hstep2
  have hg_le : (certGammaNum : ℝ) / (certGammaDen : ℝ) ≤ (gRLo : ℝ) / (S : ℝ) := by
    rw [div_le_div_iff₀ hgDR hSR]; exact_mod_cast hgR_ok
  refine ⟨hc0, hc1, hqR, hR1, hκ_ge, div_pos (Nat.cast_pos.mpr hgN0) hgDR,
    (div_lt_one hgDR).mpr (Nat.cast_lt.mpr hgN_lt), hg_le.trans hgR_ge⟩

private lemma beta_step_sound {S kappaLo p1Lo p2Lo tNum tDen bHi : Nat} {c : ℝ}
    (hS_pos : 0 < S) (hc0 : 0 < c) (hc1 : c < 1)
    (htD0 : 0 < tDen) (htN0 : 0 < tNum)
    (ht_gt : c ^ 2 < (tNum : ℝ) / (tDen : ℝ))
    (ht_lt1 : (tNum : ℝ) / (tDen : ℝ) < 1)
    (hκ_ge : (kappaLo : ℝ) / (S : ℝ) ≤ phiInf (c ^ 2) c ^ 2)
    (hp1_le : (p1Lo : ℝ) / (S : ℝ) ≤ phiInf (c ^ 2) (c ^ 2 * ((tNum : ℝ) / (tDen : ℝ))))
    (hp2_le : (p2Lo : ℝ) / (S : ℝ) ≤ phiInf (c ^ 2) (c ^ 2 / ((tNum : ℝ) / (tDen : ℝ))))
    (hbeta_ok :
      let sigLo := ((((kappaLo * (tDen - tNum)) / (tDen + tNum)) * p1Lo) / S * p2Lo) / S
      sigLo < S ∧ divCeil ((S - sigLo) * S) (S + sigLo) ≤ bHi) :
    betaTheta c ((tNum : ℝ) / (tDen : ℝ)) ≤ (bHi : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have htDR : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htD0
  set t : ℝ := (tNum : ℝ) / (tDen : ℝ)
  set sigLo : Nat := ((((kappaLo * (tDen - tNum)) / (tDen + tNum)) * p1Lo) / S * p2Lo) / S
  have ht_lt_nat : tNum < tDen := by exact_mod_cast (div_lt_one htDR).mp ht_lt1
  have hsig_le : (sigLo : ℝ) / (S : ℝ) ≤ sigmaTheta c t := by
    have hs0 : (((kappaLo * (tDen - tNum)) / (tDen + tNum) : Nat) : ℝ) / (S : ℝ) ≤
        phiInf (c ^ 2) c ^ 2 * ((1 - t) / (1 + t)) := by
      calc (((kappaLo * (tDen - tNum)) / (tDen + tNum) : Nat) : ℝ) / (S : ℝ)
          ≤ (((kappaLo * (tDen - tNum) : Nat) : ℝ) / ((tDen + tNum : Nat) : ℝ)) / (S : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = ((kappaLo : ℝ) / (S : ℝ)) * ((1 - t) / (1 + t)) := by
            rw [Nat.cast_mul, Nat.cast_sub ht_lt_nat.le, Nat.cast_add]; dsimp only [t]
            field_simp [hSR.ne', htDR.ne', show (tDen : ℝ) + (tNum : ℝ) ≠ 0 by positivity]
        _ ≤ phiInf (c ^ 2) c ^ 2 * ((1 - t) / (1 + t)) :=
            mul_le_mul_of_nonneg_right hκ_ge
              (div_nonneg (by linarith [ht_lt1]) (by have : 0 < t := lt_trans (sq_pos_of_pos hc0) ht_gt; linarith))
    exact scale_mul_floor_le hS_pos (scale_mul_floor_le hS_pos hs0 hp1_le) hp2_le
  have hσ_pos := sigmaTheta_pos hc0 hc1 ht_gt ht_lt1
  have hb_step1 : betaTheta c t ≤ (1 - (sigLo : ℝ) / (S : ℝ)) / (1 + (sigLo : ℝ) / (S : ℝ)) := by
    unfold betaTheta; rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
  have hb_step2 : (1 - (sigLo : ℝ) / (S : ℝ)) / (1 + (sigLo : ℝ) / (S : ℝ)) ≤
      ((divCeil ((S - sigLo) * S) (S + sigLo) : Nat) : ℝ) / (S : ℝ) := by
    have h1 : (1 - (sigLo : ℝ) / (S : ℝ)) / (1 + (sigLo : ℝ) / (S : ℝ)) =
        (((S - sigLo) * S : Nat) : ℝ) / ((S + sigLo : Nat) : ℝ) / (S : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hbeta_ok.1.le, Nat.cast_add]
      field_simp [hSR.ne', show (S : ℝ) + (sigLo : ℝ) ≠ 0 by positivity]
    exact h1.trans_le (div_le_div_of_nonneg_right (real_div_le_divCeil _ (Nat.add_pos_left hS_pos sigLo)) hSR.le)
  exact (hb_step1.trans hb_step2).trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hbeta_ok.2) hSR.le)

theorem certRadAtoms_valid_props :
    let c : ℝ := (certCNum : ℝ) / (certCDen : ℝ)
    let R : ℝ := (certRNum : ℝ) / (certRDen : ℝ)
    ∀ ra ∈ certRadAtoms,
      0 < ra.tDen ∧
      c ^ 2 ≤ (ra.tNum : ℝ) / (ra.tDen : ℝ) ∧
      (ra.tNum : ℝ) / (ra.tDen : ℝ) ≤ R ∧
      (ra.tNum * certQDen = certQNum * ra.tDen → (certScale : ℝ) ≤ (ra.bHi : ℝ)) ∧
      (ra.tNum * certQDen ≠ certQNum * ra.tDen →
        betaTheta c ((ra.tNum : ℝ) / (ra.tDen : ℝ)) ≤ (ra.bHi : ℝ) / (certScale : ℝ)) ∧
      ra.nlLo ≤ ra.nlHi ∧
      Real.exp (-((ra.nlHi : ℝ) / (certLogScale : ℝ))) ≤ ((ra.tNum : ℝ) / (ra.tDen : ℝ)) / R ∧
      ((ra.tNum : ℝ) / (ra.tDen : ℝ)) / R ≤ Real.exp (-((ra.nlLo : ℝ) / (certLogScale : ℝ))) := by
  obtain ⟨hc0, hc1, hqR, hR1, hκ_ge, _, _, _⟩ := certGlobalGeom_sound
  have hgeom_nat : certCNum * certCNum = certQNum ∧ certCDen * certCDen = certQDen ∧
      0 < certCNum ∧ certCNum < certCDen ∧ certQNum * certRDen < certRNum * certQDen ∧
      certRNum < certRDen := by decide +kernel
  obtain ⟨hqN_eq, hqD_eq, hcN0, hcN_lt, hqR_lt, hRN_lt⟩ := hgeom_nat
  set S := certScale
  have hS_pos : 0 < S := by unfold S certScale; norm_num
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hcDR : (0 : ℝ) < (certCDen : ℝ) := Nat.cast_pos.mpr (hcN0.trans hcN_lt)
  have hqN_pos : 0 < certQNum := by rw [← hqN_eq]; exact Nat.mul_pos hcN0 hcN0
  have hqN_lt : certQNum < certQDen := by rw [← hqN_eq, ← hqD_eq]; exact Nat.mul_lt_mul_of_lt_of_lt hcN_lt hcN_lt
  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr (hqN_pos.trans hqN_lt)
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRN0 : 0 < certRNum := by unfold certRNum; norm_num
  have hq_eq : ((certCNum : ℝ) / (certCDen : ℝ)) ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) := by
    rw [div_pow, sq, sq, ← hqN_eq, ← hqD_eq]; push_cast; rfl
  intro _ _ ra hra
  have hok := (List.all_eq_true.mp certRadAtoms_valid) ra hra
  unfold checkRadAtom at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨htD0, ht_lo⟩, ht_hi⟩, hbeta_ok⟩, hlog_ok⟩ := hok
  have htDR : (0 : ℝ) < (ra.tDen : ℝ) := Nat.cast_pos.mpr htD0
  set t : ℝ := (ra.tNum : ℝ) / (ra.tDen : ℝ)
  have ht_lo' : ((certCNum : ℝ) / (certCDen : ℝ)) ^ 2 ≤ t := by
    rw [hq_eq]; dsimp only [t]; rw [div_le_div_iff₀ hqDR htDR]; exact_mod_cast ht_lo
  have ht_hi' : t ≤ (certRNum : ℝ) / (certRDen : ℝ) := by
    dsimp only [t]; rw [div_le_div_iff₀ htDR hRDR]; exact_mod_cast ht_hi
  have htN0 : 0 < ra.tNum := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at ht_lo
    exact absurd ht_lo (not_le.mpr (Nat.mul_pos hqN_pos htD0))
  have hlog := checkLogBounds_sound (Nat.mul_pos htD0 hRN0) hlog_ok
  have hratio_eq : ((ra.tNum * certRDen : Nat) : ℝ) / ((ra.tDen * certRNum : Nat) : ℝ) =
      t / ((certRNum : ℝ) / (certRDen : ℝ)) := by
    dsimp only [t]; push_cast; field_simp [htDR.ne', hRDR.ne', Nat.cast_ne_zero.mpr hRN0.ne']
  rw [hratio_eq] at hlog
  refine ⟨htD0, ht_lo', ht_hi', ?_, ?_, hlog.1, hlog.2.1, hlog.2.2⟩
  · intro heq
    have hbeq : (ra.tNum * certQDen == certQNum * ra.tDen) = true := beq_iff_eq.mpr heq
    rw [ite_eq_left hbeq] at hbeta_ok
    exact_mod_cast of_decide_eq_true hbeta_ok
  · intro hne
    have hbeq : (ra.tNum * certQDen == certQNum * ra.tDen) = false := beq_false_of_ne hne
    rw [ite_eq_right (by rw [hbeq]; decide)] at hbeta_ok
    have ⟨hb1, hb2⟩ := (Bool.and_eq_true _ _).mp hbeta_ok
    have hbeta_ok' :
        let p1Lo := (phiBounds certQNum certQDen certPhiN S (certQNum * ra.tNum) (certQDen * ra.tDen)).1
        let p2Lo := (phiBounds certQNum certQDen certPhiN S (certQNum * ra.tDen) (certQDen * ra.tNum)).1
        let sigLo := ((((certKappaLo * (ra.tDen - ra.tNum)) / (ra.tDen + ra.tNum)) * p1Lo) / S * p2Lo) / S
        sigLo < S ∧ divCeil ((S - sigLo) * S) (S + sigLo) ≤ ra.bHi :=
      ⟨of_decide_eq_true hb1, of_decide_eq_true hb2⟩
    have ht_gt : ((certCNum : ℝ) / (certCDen : ℝ)) ^ 2 < t :=
      lt_of_le_of_ne ht_lo' fun heq => hne (by
        rw [hq_eq] at heq; dsimp only [t] at heq
        have := (div_eq_div_iff hqDR.ne' htDR.ne').mp heq
        exact_mod_cast this.symm)
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht_hi' hR1
    have hp1 := phiBounds_sound (N := certPhiN) hqN_pos hqN_lt hS_pos
      (Nat.mul_pos (hqN_pos.trans hqN_lt) htD0)
      (Nat.mul_lt_mul_of_lt_of_lt hqN_lt (by
        have : ra.tNum < ra.tDen := by
          have : t < 1 := ht_lt1; exact_mod_cast (div_lt_one htDR).mp this
        exact this))
    have hp2 := phiBounds_sound (N := certPhiN) hqN_pos hqN_lt hS_pos
      (Nat.mul_pos (hqN_pos.trans hqN_lt) htN0)
      (by
        have hlt : ((certCNum : ℝ) / (certCDen : ℝ)) ^ 2 < t := ht_gt
        rw [hq_eq] at hlt; dsimp only [t] at hlt
        rw [mul_comm certQDen ra.tNum]
        exact_mod_cast (div_lt_div_iff₀ hqDR htDR).mp hlt)
    set p1Lo := (phiBounds certQNum certQDen certPhiN S (certQNum * ra.tNum) (certQDen * ra.tDen)).1
    set p2Lo := (phiBounds certQNum certQDen certPhiN S (certQNum * ra.tDen) (certQDen * ra.tNum)).1
    have hp1_le : (p1Lo : ℝ) / (S : ℝ) ≤ phiInf ((certCNum / certCDen) ^ 2) (((certCNum / certCDen) ^ 2) * t) := by
      have h := hp1.1
      have heq : ((certQNum * ra.tNum : Nat) : ℝ) / ((certQDen * ra.tDen : Nat) : ℝ) =
          ((certCNum : ℝ) / (certCDen : ℝ)) ^ 2 * t := by
        rw [hq_eq]; dsimp only [t]; push_cast; ring
      rw [heq, ← hq_eq] at h; exact h
    have hp2_le : (p2Lo : ℝ) / (S : ℝ) ≤ phiInf ((certCNum / certCDen) ^ 2) (((certCNum / certCDen) ^ 2) / t) := by
      have h := hp2.1
      have heq : ((certQNum * ra.tDen : Nat) : ℝ) / ((certQDen * ra.tNum : Nat) : ℝ) =
          ((certCNum : ℝ) / (certCDen : ℝ)) ^ 2 / t := by
        rw [hq_eq]; dsimp only [t]; push_cast
        field_simp [hqDR.ne', htDR.ne', Nat.cast_ne_zero.mpr htN0.ne']
      rw [heq, ← hq_eq] at h; exact h
    exact beta_step_sound hS_pos hc0 hc1 htD0 htN0 ht_gt ht_lt1 hκ_ge hp1_le hp2_le hbeta_ok'

theorem certRNlog_sound :
    let R : ℝ := (certRNum : ℝ) / (certRDen : ℝ)
    certRNlogLo ≤ certRNlogHi ∧
    Real.exp (-((certRNlogHi : ℝ) / (certLogScale : ℝ))) ≤ R ∧
    R ≤ Real.exp (-((certRNlogLo : ℝ) / (certLogScale : ℝ))) := by
  have hRDR : 0 < certRDen := by unfold certRDen; norm_num
  exact checkLogBounds_sound hRDR certRNlog_valid

end Korenblum68a
