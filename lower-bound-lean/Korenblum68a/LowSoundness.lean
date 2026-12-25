module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.ThetaEnclosures
public import Korenblum68a.HybridCriterion

/-!
# Soundness of `certC68a : HybridCert`, Kernel Chunk Bounds, and Low Degrees (`0 ≤ k < 1560`)

Proves:
1. `qPowTable_sound`: exact `[lo, hi]` bounds for `q ^ d` (`0 ≤ d ≤ 36`).
2. Construction of `certC68a : HybridCert` from `certRadAtoms` and flattened `certKernAtoms`.
3. `evalKernAtomBounds_sound` and `evalNuBounds_sound` against `certC68a.nuHat k`.
4. `certNuCutHi_sound`: `certC68a.nuHat k ≤ (certNuCutHi / (V_SCALE * S)) * q ^ (k - k_cut)` for `k ≥ k_cut`.
5. `low_degrees_valid`: `A_k ≥ 0` and `B_k ≥ 0` for all `0 ≤ k < certKCut`.
-/

open scoped BigOperators

@[expose] public section

namespace Korenblum68a

/-- Flattened list of all 726 kernel atoms across the 21 chunks. -/
def certKernAtoms : List KernAtom :=
  certKernChunks.flatMap (·.atoms)

/-- Exact real `c = 26377557 / 50000000`. -/
noncomputable def certC : ℝ := (certCNum : ℝ) / (certCDen : ℝ)

/-- Exact real `R = 99999 / 100000`. -/
noncomputable def certR : ℝ := (certRNum : ℝ) / (certRDen : ℝ)

/-- Exact real `q = c ^ 2`. -/
noncomputable def certQ : ℝ := certC ^ 2

lemma certQNum_pos : 0 < certQNum := by unfold certQNum; norm_num
lemma certQDen_pos : 0 < certQDen := by unfold certQDen; norm_num
lemma certRDen_pos : 0 < certRDen := by unfold certRDen; norm_num
lemma certRNum_lt_RDen : certRNum < certRDen := by unfold certRNum certRDen; norm_num
lemma certGammaDen_pos : 0 < certGammaDen := by unfold certGammaDen; norm_num
lemma certQ_eq : certQ = (certQNum : ℝ) / (certQDen : ℝ) := by
  have hqN : certCNum * certCNum = certQNum := by unfold certCNum certQNum; norm_num
  have hqD : certCDen * certCDen = certQDen := by unfold certCDen certQDen; norm_num
  unfold certQ certC
  rw [div_pow, sq, sq, ← hqN, ← hqD]; push_cast; rfl

lemma certQ_pos : 0 < certQ := by
  have hg := certGlobalGeom_sound; exact sq_pos_of_pos hg.1

lemma certQ_lt_one : certQ < 1 := by
  have hg := certGlobalGeom_sound; exact hg.2.2.1.trans hg.2.2.2.1

lemma certScale_pos : 0 < certScale := by unfold certScale; norm_num
lemma certWScale_pos : 0 < certWScale := by unfold certWScale; norm_num
lemma certVScale_pos : 0 < certVScale := by unfold certVScale; norm_num
lemma certKernCDen_pos : 0 < certKernCDen := by unfold certKernCDen; norm_num

lemma certKernAtom_valid {ka : KernAtom} (hka : ka ∈ certKernAtoms) :
    ka.m ≤ certMMax ∧ ka.cNum ≤ certKernCDen ∧
    certQNum * certKernCDen < ka.cNum * certQDen := by
  unfold certKernAtoms at hka
  rw [List.mem_flatMap] at hka
  obtain ⟨ch, hch, hmem⟩ := hka
  have hchk := (List.all_eq_true.mp certKernChunks_valid) ch hch
  unfold checkKernChunk at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hak := (List.all_eq_true.mp hchk.2) ka hmem
  unfold checkKernAtom at hak
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hak
  exact ⟨hak.1.1.1.1, hak.1.1.1.2, hak.1.1.2⟩

/-- Real value of kernel atom parameter `s_j = (cNum / 10^18) * q ^ m`. -/
noncomputable def kernAtomS (ka : KernAtom) : ℝ :=
  ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m

lemma kernAtomS_pos {ka : KernAtom} (hka : ka ∈ certKernAtoms) : 0 < kernAtomS ka := by
  have hv := certKernAtom_valid hka
  have hcN_pos : 0 < ka.cNum := Nat.pos_of_ne_zero fun h0 => by
    have hlt := hv.2.2; rw [h0, zero_mul] at hlt
    exact absurd hlt (not_lt.mpr (Nat.zero_le _))
  unfold kernAtomS
  exact mul_pos (div_pos (Nat.cast_pos.mpr hcN_pos) (Nat.cast_pos.mpr certKernCDen_pos))
    (pow_pos certQ_pos ka.m)

lemma kernAtomS_le_one {ka : KernAtom} (hka : ka ∈ certKernAtoms) : kernAtomS ka ≤ 1 := by
  have hv := certKernAtom_valid hka
  unfold kernAtomS
  have hc_le : (ka.cNum : ℝ) / (certKernCDen : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr certKernCDen_pos)).mpr (Nat.cast_le.mpr hv.2.1)
  have hqm_le : certQ ^ ka.m ≤ 1 := pow_le_one₀ certQ_pos.le certQ_lt_one.le
  calc ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m ≤ 1 * 1 :=
        mul_le_mul hc_le hqm_le (pow_nonneg certQ_pos.le _) zero_le_one
    _ = 1 := mul_one 1

/-- The certified hybrid moment-duality package `certC68a : HybridCert`. -/
noncomputable def certC68a : HybridCert where
  c := certC
  hc0 := certGlobalGeom_sound.1
  hc1 := certGlobalGeom_sound.2.1
  R := certR
  hRq := certGlobalGeom_sound.2.2.1.le
  hR1 := certGlobalGeom_sound.2.2.2.1
  nRad := certRadAtoms.length
  tRad := fun i => let ra := certRadAtoms[i]; (ra.tNum : ℝ) / (ra.tDen : ℝ)
  wRad := fun i => let ra := certRadAtoms[i]; (ra.W : ℝ) / (certWScale : ℝ)
  htRad := fun i => by
    have h := certRadAtoms_valid_props certRadAtoms[i] (List.getElem_mem i.isLt)
    exact ⟨h.2.1, h.2.2.1⟩
  hwRad := fun i => by positivity
  nKern := certKernAtoms.length
  sKern := fun j => kernAtomS certKernAtoms[j]
  vKern := fun j => (certKernAtoms[j].V : ℝ) / (certVScale : ℝ)
  hsKern := fun j => kernAtomS_pos (List.getElem_mem j.isLt)
  hvKern := fun j => by positivity
  γR := (certGammaNum : ℝ) / (certGammaDen : ℝ)
  hγR := certGlobalGeom_sound.2.2.2.2.2.1.le

/-! ### 1. `qPowTable` Soundness -/

lemma buildQTableAux_getPair (n : Nat) :
    ∀ (lo hi d : Nat) (x : ℝ), d ≤ n → 0 ≤ x →
      (lo : ℝ) / (certScale : ℝ) ≤ x → x ≤ (hi : ℝ) / (certScale : ℝ) →
      ((listGetPair (buildQTableAux n lo hi) d).1 : ℝ) / (certScale : ℝ) ≤ x * certQ ^ d ∧
      x * certQ ^ d ≤ ((listGetPair (buildQTableAux n lo hi) d).2 : ℝ) / (certScale : ℝ) := by
  have hS : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
  have hqD_pos : 0 < certQDen := by exact_mod_cast hqDR
  induction n with
  | zero =>
    intro lo hi d x hd _ hlo hhi
    have hd0 : d = 0 := by omega
    subst hd0; simpa [buildQTableAux, listGetPair] using And.intro hlo hhi
  | succ n ih =>
    intro lo hi d x hd hx0 hlo hhi
    cases d with
    | zero => simpa [buildQTableAux, listGetPair] using And.intro hlo hhi
    | succ d' =>
      have hlo' : (((lo * certQNum) / certQDen : Nat) : ℝ) / (certScale : ℝ) ≤ x * certQ := by
        calc (((lo * certQNum) / certQDen : Nat) : ℝ) / (certScale : ℝ)
            ≤ (((lo * certQNum : Nat) : ℝ) / (certQDen : ℝ)) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hS.le
          _ = ((lo : ℝ) / (certScale : ℝ)) * certQ := by rw [certQ_eq]; push_cast; ring
          _ ≤ x * certQ := mul_le_mul_of_nonneg_right hlo certQ_pos.le
      have hhi' : x * certQ ≤ ((divCeil (hi * certQNum) certQDen : Nat) : ℝ) / (certScale : ℝ) := by
        calc x * certQ ≤ ((hi : ℝ) / (certScale : ℝ)) * certQ :=
              mul_le_mul_of_nonneg_right hhi certQ_pos.le
          _ = (((hi * certQNum : Nat) : ℝ) / (certQDen : ℝ)) / (certScale : ℝ) := by
              rw [certQ_eq]; push_cast; ring
          _ ≤ ((divCeil (hi * certQNum) certQDen : Nat) : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (real_div_le_divCeil _ hqD_pos) hS.le
      have h := ih ((lo * certQNum) / certQDen) (divCeil (hi * certQNum) certQDen) d' (x * certQ)
        (by omega) (mul_nonneg hx0 certQ_pos.le) hlo' hhi'
      simpa only [buildQTableAux, listGetPair, List.drop_succ_cons, pow_succ', mul_assoc] using h

theorem qPowTable_sound {d : Nat} (hd : d ≤ certWBand) :
    ((listGetPair qPowTable d).1 : ℝ) / (certScale : ℝ) ≤ certQ ^ d ∧
    certQ ^ d ≤ ((listGetPair qPowTable d).2 : ℝ) / (certScale : ℝ) := by
  have hS : (certScale : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr certScale_pos.ne'
  have h := buildQTableAux_getPair certWBand certScale certScale d 1 hd zero_le_one
    (by rw [div_self hS]) (by rw [div_self hS])
  simpa [qPowTable] using h

/-! ### 2. Kernel Weight & `nuHat` Bounds Soundness -/

lemma evalKernAtomBounds_sound {k : Nat} {ka : KernAtom} (hka : ka ∈ certKernAtoms) :
    let qt := qPowTable
    let qW := (listGetPair qt certWBand).2
    let res := evalKernAtomBounds qt qW k ka
    (res.1 : ℝ) / (certScale : ℝ) ≤ kernelWeight certQ (kernAtomS ka) k ∧
    kernelWeight certQ (kernAtomS ka) k ≤ (res.2 : ℝ) / (certScale : ℝ) := by
  have hv := certKernAtom_valid hka
  have hS_pos : 0 < certScale := certScale_pos
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr hS_pos
  have hcDR : (0 : ℝ) < (certKernCDen : ℝ) := Nat.cast_pos.mpr certKernCDen_pos
  have hs_pos : 0 < kernAtomS ka := kernAtomS_pos hka
  have hs_le1 : kernAtomS ka ≤ 1 := kernAtomS_le_one hka
  have hqW_ge : certQ ^ certWBand ≤ ((listGetPair qPowTable certWBand).2 : ℝ) / (certScale : ℝ) :=
    (qPowTable_sound le_rfl).2
  set qW := (listGetPair qPowTable certWBand).2
  have hqW0 : 0 ≤ (qW : ℝ) / (certScale : ℝ) := by positivity
  have hq_lb : certQ < (ka.cNum : ℝ) / (certKernCDen : ℝ) := by
    rw [certQ_eq]
    have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
    rw [div_lt_div_iff₀ hqDR hcDR]; exact_mod_cast hv.2.2
  have hc_pos : 0 < (ka.cNum : ℝ) / (certKernCDen : ℝ) := certQ_pos.trans hq_lb
  dsimp only
  unfold evalKernAtomBounds
  by_cases h1 : k + certWBand ≤ ka.m
  · simp only [h1, ↓reduceIte]
    have hq_small : certQ ^ (ka.m - k) ≤ certQ ^ certWBand :=
      pow_le_pow_of_le_one certQ_pos.le certQ_lt_one.le (by omega)
    constructor
    · by_cases hqs : certScale ≤ qW
      · rw [Nat.sub_eq_zero_of_le hqs, Nat.cast_zero, zero_div]
        exact kernelWeight_nonneg certQ_pos.le hs_pos k
      · rw [Nat.cast_sub (le_of_not_ge hqs), sub_div, div_self hSR.ne']
        have hqk_pos : 0 < certQ ^ k := pow_pos certQ_pos k
        have hsm : kernAtomS ka / certQ ^ k ≤ (qW : ℝ) / (certScale : ℝ) := by
          unfold kernAtomS
          rw [show ka.m = k + (ka.m - k) by omega, pow_add]
          calc ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * (certQ ^ k * certQ ^ (ka.m - k)) / certQ ^ k
              = ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ (ka.m - k) := by field_simp [hqk_pos.ne']
            _ ≤ 1 * certQ ^ certWBand := mul_le_mul ((div_le_one hcDR).mpr (Nat.cast_le.mpr hv.2.1)) hq_small
                  (pow_nonneg certQ_pos.le _) zero_le_one
            _ ≤ (qW : ℝ) / (certScale : ℝ) := by linarith
        unfold kernelWeight
        rw [le_div_iff₀ (by positivity)]
        have : (1 - (qW : ℝ) / (certScale : ℝ)) * (certQ ^ k + kernAtomS ka) ≤
            1 * certQ ^ k := by
          have hqW_le1 : (qW : ℝ) / (certScale : ℝ) ≤ 1 :=
            (div_le_one hSR).mpr (Nat.cast_le.mpr (le_of_not_ge hqs))
          have hs_nn : 0 ≤ (1 - (qW : ℝ) / (certScale : ℝ)) * (kernAtomS ka) :=
            mul_nonneg (sub_nonneg.mpr hqW_le1) hs_pos.le
          have hsub : (1 - (qW : ℝ) / (certScale : ℝ)) * (certQ ^ k + kernAtomS ka) =
              certQ ^ k - ((qW : ℝ) / (certScale : ℝ) * certQ ^ k - (1 - (qW : ℝ) / (certScale : ℝ)) * kernAtomS ka) := by ring
          have := mul_le_mul_of_nonneg_right hsm hqk_pos.le
          rw [div_mul_cancel₀ _ hqk_pos.ne'] at this
          nlinarith
        nlinarith [mul_nonneg hs_pos.le hqk_pos.le]
    · unfold kernelWeight
      have h1_le : (1 + kernAtomS ka) * certQ ^ k / (certQ ^ k + kernAtomS ka) ≤ 1 + kernAtomS ka := by
        rw [div_le_iff₀ (add_pos (pow_pos certQ_pos k) hs_pos)]; nlinarith [hs_pos]
      have hs_le_qW : kernAtomS ka ≤ (qW : ℝ) / (certScale : ℝ) := by
        unfold kernAtomS
        calc ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m
            ≤ 1 * certQ ^ certWBand := mul_le_mul ((div_le_one hcDR).mpr (Nat.cast_le.mpr hv.2.1))
              (pow_le_pow_of_le_one certQ_pos.le certQ_lt_one.le (by omega))
              (pow_nonneg certQ_pos.le _) zero_le_one
          _ ≤ (qW : ℝ) / (certScale : ℝ) := by linarith
      rw [Nat.cast_add, add_div, div_self hSR.ne']
      linarith
  · simp only [h1, ↓reduceIte]
    by_cases h2 : ka.m + certWBand ≤ k
    · simp only [h2, ↓reduceIte]
      constructor
      · simp only [Nat.cast_zero, zero_div]; exact kernelWeight_nonneg certQ_pos.le hs_pos k
      · unfold kernelWeight
        have hqm_pos : 0 < certQ ^ ka.m := pow_pos certQ_pos ka.m
        have hqk_le : certQ ^ k ≤ certQ ^ (ka.m + certWBand) :=
          pow_le_pow_of_le_one certQ_pos.le certQ_lt_one.le h2
        calc (1 + kernAtomS ka) * certQ ^ k / (certQ ^ k + kernAtomS ka)
            ≤ 2 * certQ ^ k / kernAtomS ka := by
              refine div_le_div₀ (mul_nonneg (by norm_num) (pow_nonneg certQ_pos.le k))
                (by nlinarith [pow_pos certQ_pos k]) hs_pos (by linarith [pow_pos certQ_pos k])
          _ ≤ 2 * (certQ ^ ka.m * certQ ^ certWBand) / (((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m) := by
              unfold kernAtomS
              have hnum : certQ ^ k ≤ certQ ^ ka.m * certQ ^ certWBand := by rwa [← pow_add]
              gcongr
          _ = 2 * certQ ^ certWBand / ((ka.cNum : ℝ) / (certKernCDen : ℝ)) := by
              field_simp [hqm_pos.ne', hc_pos.ne']
          _ ≤ 2 * certQ ^ certWBand / certQ :=
              div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg certQ_pos.le _))
                certQ_pos hq_lb.le
          _ ≤ 8 * certQ ^ certWBand := by
              have hq_lb0 : (1 : ℝ) / 4 ≤ certQ := by
                rw [certQ_eq]; unfold certQNum certQDen; norm_num
              have hqW_nn : 0 ≤ certQ ^ certWBand := pow_nonneg certQ_pos.le _
              rw [div_le_iff₀ certQ_pos]; nlinarith
          _ ≤ ((8 * qW : Nat) : ℝ) / (certScale : ℝ) := by
              calc 8 * certQ ^ certWBand ≤ 8 * ((qW : ℝ) / (certScale : ℝ)) := by linarith
                _ = ((8 * qW : Nat) : ℝ) / (certScale : ℝ) := by push_cast; ring
    · simp only [h2, ↓reduceIte]
      -- Middle band: |k - ka.m| < certWBand
      set qmP := if ka.m < certWBand then listGetPair qPowTable ka.m else (0, qW)
      have hqm : (qmP.1 : ℝ) / (certScale : ℝ) ≤ certQ ^ ka.m ∧
          certQ ^ ka.m ≤ (qmP.2 : ℝ) / (certScale : ℝ) := by
        dsimp only [qmP]
        split_ifs with hm
        · exact qPowTable_sound hm.le
        · exact ⟨by simp only [Nat.cast_zero, zero_div]; exact pow_nonneg certQ_pos.le _,
            (pow_le_pow_of_le_one certQ_pos.le certQ_lt_one.le (by omega)).trans hqW_ge⟩
      have hnumLo : ((certKernCDen * certScale + ka.cNum * qmP.1 : Nat) : ℝ) / ((certKernCDen * certScale : Nat) : ℝ) ≤
          1 + kernAtomS ka := by
        unfold kernAtomS; push_cast
        have h1 : (ka.cNum : ℝ) * (qmP.1 : ℝ) / ((certKernCDen : ℝ) * (certScale : ℝ)) =
            ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * ((qmP.1 : ℝ) / (certScale : ℝ)) := by ring
        rw [add_div, div_self (mul_ne_zero hcDR.ne' hSR.ne'), h1]
        linarith [mul_le_mul_of_nonneg_left hqm.1 hc_pos.le]
      have hnumHi : 1 + kernAtomS ka ≤
          ((certKernCDen * certScale + ka.cNum * qmP.2 : Nat) : ℝ) / ((certKernCDen * certScale : Nat) : ℝ) := by
        unfold kernAtomS; push_cast
        have h1 : (ka.cNum : ℝ) * (qmP.2 : ℝ) / ((certKernCDen : ℝ) * (certScale : ℝ)) =
            ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * ((qmP.2 : ℝ) / (certScale : ℝ)) := by ring
        rw [add_div, div_self (mul_ne_zero hcDR.ne' hSR.ne'), h1]
        linarith [mul_le_mul_of_nonneg_left hqm.2 hc_pos.le]
      set numLo := certKernCDen * certScale + ka.cNum * qmP.1
      set numHi := certKernCDen * certScale + ka.cNum * qmP.2
      have hnum_pos : 0 < numLo := Nat.add_pos_left (Nat.mul_pos certKernCDen_pos hS_pos) _
      have hnumH_pos : 0 < numHi := Nat.add_pos_left (Nat.mul_pos certKernCDen_pos hS_pos) _
      by_cases hkm : k ≤ ka.m
      · simp only [hkm, ↓reduceIte]
        have hd_le : ka.m - k ≤ certWBand := by omega
        have hqd := qPowTable_sound hd_le
        set qdLo := (listGetPair qPowTable (ka.m - k)).1
        set qdHi := (listGetPair qPowTable (ka.m - k)).2
        have hqk_pos : 0 < certQ ^ k := pow_pos certQ_pos k
        have hkw_eq : kernelWeight certQ (kernAtomS ka) k =
            (1 + kernAtomS ka) / (1 + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ (ka.m - k)) := by
          unfold kernelWeight kernAtomS
          have hpow : certQ ^ ka.m = certQ ^ k * certQ ^ (ka.m - k) := by
            rw [← pow_add]; exact congrArg (certQ ^ ·) (by omega)
          rw [hpow]; field_simp [hqk_pos.ne']
        have hdenLo : ((certKernCDen * certScale + ka.cNum * qdLo : Nat) : ℝ) / ((certKernCDen * certScale : Nat) : ℝ) ≤
            1 + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ (ka.m - k) := by
          push_cast; rw [add_div, div_self (mul_ne_zero hcDR.ne' hSR.ne'),
            show (ka.cNum : ℝ) * (qdLo : ℝ) / ((certKernCDen : ℝ) * (certScale : ℝ)) =
              ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * ((qdLo : ℝ) / (certScale : ℝ)) by ring]
          linarith [mul_le_mul_of_nonneg_left hqd.1 hc_pos.le]
        have hdenHi : 1 + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ (ka.m - k) ≤
            ((certKernCDen * certScale + ka.cNum * qdHi : Nat) : ℝ) / ((certKernCDen * certScale : Nat) : ℝ) := by
          push_cast; rw [add_div, div_self (mul_ne_zero hcDR.ne' hSR.ne'),
            show (ka.cNum : ℝ) * (qdHi : ℝ) / ((certKernCDen : ℝ) * (certScale : ℝ)) =
              ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * ((qdHi : ℝ) / (certScale : ℝ)) by ring]
          linarith [mul_le_mul_of_nonneg_left hqd.2 hc_pos.le]
        set denLo := certKernCDen * certScale + ka.cNum * qdLo
        set denHi := certKernCDen * certScale + ka.cNum * qdHi
        have hdL_pos : 0 < denLo := Nat.add_pos_left (Nat.mul_pos certKernCDen_pos hS_pos) _
        have hdH_pos : 0 < denHi := Nat.add_pos_left (Nat.mul_pos certKernCDen_pos hS_pos) _
        rw [hkw_eq]
        constructor
        · calc (((numLo * certScale) / denHi : Nat) : ℝ) / (certScale : ℝ)
              ≤ ((numLo * certScale : Nat) : ℝ) / (denHi : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
            _ = ((numLo : ℝ) / ((certKernCDen * certScale : Nat) : ℝ)) /
                ((denHi : ℝ) / ((certKernCDen * certScale : Nat) : ℝ)) := by
                push_cast; field_simp [hSR.ne', hcDR.ne', Nat.cast_ne_zero.mpr hdH_pos.ne']
            _ ≤ _ := div_le_div₀ (add_nonneg zero_le_one (by linarith [hs_pos])) hnumLo
                  (add_pos zero_lt_one (mul_pos hc_pos (pow_pos certQ_pos _))) hdenHi
        · calc (1 + kernAtomS ka) / (1 + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ (ka.m - k))
              ≤ ((numHi : ℝ) / ((certKernCDen * certScale : Nat) : ℝ)) /
                ((denLo : ℝ) / ((certKernCDen * certScale : Nat) : ℝ)) :=
                div_le_div₀ (div_nonneg (Nat.cast_nonneg _) (by positivity)) hnumHi
                  (div_pos (Nat.cast_pos.mpr hdL_pos) (Nat.cast_pos.mpr (Nat.mul_pos certKernCDen_pos hS_pos))) hdenLo
            _ = ((numHi * certScale : Nat) : ℝ) / (denLo : ℝ) / (certScale : ℝ) := by
                push_cast; field_simp [hSR.ne', hcDR.ne', Nat.cast_ne_zero.mpr hdL_pos.ne']
            _ ≤ ((divCeil (numHi * certScale) denLo : Nat) : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (real_div_le_divCeil _ hdL_pos) hSR.le
      · simp only [hkm, ↓reduceIte]
        have hd_le : k - ka.m ≤ certWBand := by omega
        have hqd := qPowTable_sound hd_le
        set qdLo := (listGetPair qPowTable (k - ka.m)).1
        set qdHi := (listGetPair qPowTable (k - ka.m)).2
        have hqm_pos : 0 < certQ ^ ka.m := pow_pos certQ_pos ka.m
        have hkw_eq : kernelWeight certQ (kernAtomS ka) k =
            (1 + kernAtomS ka) * (certQ ^ (k - ka.m) / (certQ ^ (k - ka.m) + (ka.cNum : ℝ) / (certKernCDen : ℝ))) := by
          unfold kernelWeight kernAtomS
          have hpow : certQ ^ k = certQ ^ ka.m * certQ ^ (k - ka.m) := by
            rw [← pow_add]; exact congrArg (certQ ^ ·) (by omega)
          rw [hpow]; field_simp [hqm_pos.ne']
        have hr_mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
            x / (x + (ka.cNum : ℝ) / (certKernCDen : ℝ)) ≤ y / (y + (ka.cNum : ℝ) / (certKernCDen : ℝ)) := by
          intro x y hx hxy
          rw [div_le_div_iff₀ (add_pos_of_nonneg_of_pos hx hc_pos)
            (add_pos_of_nonneg_of_pos (hx.trans hxy) hc_pos)]
          nlinarith
        have hdenLo_pos : 0 < certKernCDen * qdLo + ka.cNum * certScale :=
          Nat.add_pos_right _ (Nat.mul_pos (by
            by_contra h0; push Not at h0; interval_cases ka.cNum; exact (by omega : False)) hS_pos)
        have hdenHi_pos : 0 < certKernCDen * qdHi + ka.cNum * certScale :=
          Nat.add_pos_right _ (Nat.mul_pos (by
            by_contra h0; push Not at h0; interval_cases ka.cNum; exact (by omega : False)) hS_pos)
        set rLo := (certKernCDen * qdLo * certScale) / (certKernCDen * qdLo + ka.cNum * certScale)
        set rHi := divCeil (certKernCDen * qdHi * certScale) (certKernCDen * qdHi + ka.cNum * certScale)
        have hrLo_le : (rLo : ℝ) / (certScale : ℝ) ≤
            certQ ^ (k - ka.m) / (certQ ^ (k - ka.m) + (ka.cNum : ℝ) / (certKernCDen : ℝ)) := by
          calc (rLo : ℝ) / (certScale : ℝ)
              ≤ ((certKernCDen * qdLo * certScale : Nat) : ℝ) /
                  ((certKernCDen * qdLo + ka.cNum * certScale : Nat) : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
            _ = ((qdLo : ℝ) / (certScale : ℝ)) /
                  ((qdLo : ℝ) / (certScale : ℝ) + (ka.cNum : ℝ) / (certKernCDen : ℝ)) := by
                push_cast; field_simp [hSR.ne', hcDR.ne']
            _ ≤ _ := hr_mono _ _ (by positivity) hqd.1
        have hrHi_ge : certQ ^ (k - ka.m) / (certQ ^ (k - ka.m) + (ka.cNum : ℝ) / (certKernCDen : ℝ)) ≤
            (rHi : ℝ) / (certScale : ℝ) := by
          calc certQ ^ (k - ka.m) / (certQ ^ (k - ka.m) + (ka.cNum : ℝ) / (certKernCDen : ℝ))
              ≤ ((qdHi : ℝ) / (certScale : ℝ)) /
                  ((qdHi : ℝ) / (certScale : ℝ) + (ka.cNum : ℝ) / (certKernCDen : ℝ)) :=
                hr_mono _ _ (pow_nonneg certQ_pos.le _) hqd.2
            _ = ((certKernCDen * qdHi * certScale : Nat) : ℝ) /
                  ((certKernCDen * qdHi + ka.cNum * certScale : Nat) : ℝ) / (certScale : ℝ) := by
                push_cast; field_simp [hSR.ne', hcDR.ne']
            _ ≤ (rHi : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (real_div_le_divCeil _ hdenHi_pos) hSR.le
        rw [hkw_eq]
        constructor
        · calc (((numLo * rLo) / (certKernCDen * certScale) : Nat) : ℝ) / (certScale : ℝ)
              ≤ ((numLo * rLo : Nat) : ℝ) / ((certKernCDen * certScale : Nat) : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
            _ = ((numLo : ℝ) / ((certKernCDen * certScale : Nat) : ℝ)) * ((rLo : ℝ) / (certScale : ℝ)) := by
                push_cast; ring
            _ ≤ _ := mul_le_mul hnumLo hrLo_le (by positivity) (by positivity)
        · calc (1 + kernAtomS ka) * (certQ ^ (k - ka.m) / (certQ ^ (k - ka.m) + (ka.cNum : ℝ) / (certKernCDen : ℝ)))
              ≤ ((numHi : ℝ) / ((certKernCDen * certScale : Nat) : ℝ)) * ((rHi : ℝ) / (certScale : ℝ)) :=
                mul_le_mul hnumHi hrHi_ge
                  (div_nonneg (pow_nonneg certQ_pos.le _)
                    (add_pos_of_nonneg_of_pos (pow_nonneg certQ_pos.le _) hc_pos).le)
                  (by positivity)
            _ = ((numHi * rHi : Nat) : ℝ) / ((certKernCDen * certScale : Nat) : ℝ) / (certScale : ℝ) := by
                push_cast; ring
            _ ≤ ((divCeil (numHi * rHi) (certKernCDen * certScale) : Nat) : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (real_div_le_divCeil _ (Nat.mul_pos certKernCDen_pos hS_pos)) hSR.le

lemma certVRatio_eq : (certVRatio : ℝ) = (certVScale : ℝ) / (certWScale : ℝ) := by
  unfold certVRatio certVScale certWScale; norm_num

private lemma fin_sum_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ j : Fin l.length, f l[j]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun j : Fin (t.length + 1) => f (a :: t)[j])

private lemma const_le_list_sum_map_mul {α : Type*} (l : List α) (w f : α → ℝ) (c : ℝ)
    (hw : ∀ x ∈ l, 0 ≤ w x) (hf : ∀ x ∈ l, c ≤ f x) :
    (l.map w).sum * c ≤ (l.map fun x => w x * f x).sum := by
  induction l with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf x List.mem_cons_self) (hw x List.mem_cons_self))
      (ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (fun y hy => hf y (List.mem_cons_of_mem _ hy)))

private lemma list_sum_map_mul_le {α : Type*} (l : List α) (w f : α → ℝ) (c : ℝ)
    (hw : ∀ x ∈ l, 0 ≤ w x) (hf : ∀ x ∈ l, f x ≤ c) :
    (l.map fun x => w x * f x).sum ≤ (l.map w).sum * c := by
  induction l with
  | nil => simp
  | cons x r ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf x List.mem_cons_self) (hw x List.mem_cons_self))
      (ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) (fun y hy => hf y (List.mem_cons_of_mem _ hy)))

lemma certC68a_nuHat_eq (k : Nat) :
    certC68a.nuHat k =
      ((certKernAtoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum) := by
  unfold HybridCert.nuHat
  exact fin_sum_eq_list_map_sum certKernAtoms
    (fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k)

lemma foldl_atoms_nu_sound (k : Nat) (atoms : List KernAtom) (hatoms : ∀ ka ∈ atoms, ka ∈ certKernAtoms)
    (aLo aHi : Nat) (sumA : ℝ)
    (hLo : (aLo : ℝ) / ((certVScale * certScale : Nat) : ℝ) ≤ sumA)
    (hHi : sumA ≤ (aHi : ℝ) / ((certVScale * certScale : Nat) : ℝ)) :
    let qt := qPowTable
    let qW := (listGetPair qt certWBand).2
    let res := atoms.foldl (fun (p : Nat × Nat) ka =>
      let (hLo', hHi') := evalKernAtomBounds qt qW k ka
      (p.1 + ka.V * hLo', p.2 + ka.V * hHi')) (aLo, aHi)
    (res.1 : ℝ) / ((certVScale * certScale : Nat) : ℝ) ≤
      sumA + (atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ∧
    sumA + (atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ≤
      (res.2 : ℝ) / ((certVScale * certScale : Nat) : ℝ) := by
  have hVR : (0 : ℝ) < (certVScale : ℝ) := Nat.cast_pos.mpr certVScale_pos
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  induction atoms generalizing aLo aHi sumA with
  | nil => simpa using And.intro hLo hHi
  | cons ka rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hka_mem : ka ∈ certKernAtoms := hatoms ka List.mem_cons_self
    have hbd := evalKernAtomBounds_sound (k := k) hka_mem
    set h := evalKernAtomBounds qPowTable (listGetPair qPowTable certWBand).2 k ka
    have hLo' : ((aLo + ka.V * h.1 : Nat) : ℝ) / ((certVScale * certScale : Nat) : ℝ) ≤
        sumA + ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k := by
      push_cast at hLo ⊢; rw [add_div]
      have ht : ((ka.V : ℝ) * (h.1 : ℝ)) / ((certVScale : ℝ) * (certScale : ℝ)) =
          ((ka.V : ℝ) / (certVScale : ℝ)) * ((h.1 : ℝ) / (certScale : ℝ)) := by ring
      rw [ht]
      exact add_le_add hLo (mul_le_mul_of_nonneg_left hbd.1 (div_nonneg (Nat.cast_nonneg _) hVR.le))
    have hHi' : sumA + ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k ≤
        ((aHi + ka.V * h.2 : Nat) : ℝ) / ((certVScale * certScale : Nat) : ℝ) := by
      push_cast at hHi ⊢; rw [add_div]
      have ht : ((ka.V : ℝ) * (h.2 : ℝ)) / ((certVScale : ℝ) * (certScale : ℝ)) =
          ((ka.V : ℝ) / (certVScale : ℝ)) * ((h.2 : ℝ) / (certScale : ℝ)) := by ring
      rw [ht]
      exact add_le_add hHi (mul_le_mul_of_nonneg_left hbd.2 (div_nonneg (Nat.cast_nonneg _) hVR.le))
    have hrec := ih (fun x hx => hatoms x (List.mem_cons_of_mem _ hx))
      (aLo + ka.V * h.1) (aHi + ka.V * h.2)
      (sumA + ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k) hLo' hHi'
    simpa only [add_assoc] using hrec

lemma foldl_chunks_nu_sound (k : Nat) (chunks : List KernChunk)
    (hchunks : ∀ ch ∈ chunks, ch ∈ certKernChunks)
    (accLo accHi : Nat) (sumA : ℝ)
    (hLo : (accLo : ℝ) / ((certVScale * certScale : Nat) : ℝ) ≤ sumA)
    (hHi : sumA ≤ (accHi : ℝ) / ((certVScale * certScale : Nat) : ℝ)) :
    let qt := qPowTable
    let qW := (listGetPair qt certWBand).2
    let res := chunks.foldl (fun (p : Nat × Nat) ch =>
      if k + certWBand ≤ ch.mMin then
        (p.1 + ch.vSum * (certScale - qW), p.2 + ch.vSum * (certScale + qW))
      else if ch.mMax + certWBand ≤ k then
        (p.1, p.2 + ch.vSum * (8 * qW))
      else
        ch.atoms.foldl (fun (a : Nat × Nat) ka =>
          let (hLo', hHi') := evalKernAtomBounds qt qW k ka
          (a.1 + ka.V * hLo', a.2 + ka.V * hHi')) p) (accLo, accHi)
    (res.1 : ℝ) / ((certVScale * certScale : Nat) : ℝ) ≤
      sumA + ((chunks.flatMap (·.atoms)).map fun ka =>
        ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ∧
    sumA + ((chunks.flatMap (·.atoms)).map fun ka =>
        ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ≤
      (res.2 : ℝ) / ((certVScale * certScale : Nat) : ℝ) := by
  have hVR : (0 : ℝ) < (certVScale : ℝ) := Nat.cast_pos.mpr certVScale_pos
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hqW_ge : certQ ^ certWBand ≤ ((listGetPair qPowTable certWBand).2 : ℝ) / (certScale : ℝ) :=
    (qPowTable_sound le_rfl).2
  set qW := (listGetPair qPowTable certWBand).2
  have hfold_vsum : ∀ (as : List KernAtom) (init : Nat),
      as.foldl (fun acc ka => acc + ka.V) init = init + (as.map (·.V)).sum := by
    intro as
    induction as with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  induction chunks generalizing accLo accHi sumA with
  | nil => simpa using And.intro hLo hHi
  | cons ch rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.map_append, List.sum_append]
    have hch_mem : ch ∈ certKernChunks := hchunks ch List.mem_cons_self
    have hchk := (List.all_eq_true.mp certKernChunks_valid) ch hch_mem
    unfold checkKernChunk at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hvSum_eq, hatoms_ok⟩ := hchk
    have hvsum : (ch.atoms.map (·.V)).sum = ch.vSum := by
      have := hfold_vsum ch.atoms 0; omega
    have hsum_vsum : (ch.atoms.map fun ka => (ka.V : ℝ)).sum = (ch.vSum : ℝ) := by
      rw [← hvsum]; push_cast; induction ch.atoms with
      | nil => simp
      | cons x r ihr => simp [ihr]
    have hch_atoms : ∀ ka ∈ ch.atoms, ka ∈ certKernAtoms := fun ka hka =>
      List.mem_flatMap.mpr ⟨ch, hch_mem, hka⟩
    by_cases h1 : k + certWBand ≤ ch.mMin
    · simp only [h1, ↓reduceIte]
      have hterm_bd : ∀ ka ∈ ch.atoms,
          (((certScale - qW : Nat) : ℝ) / (certScale : ℝ)) ≤ kernelWeight certQ (kernAtomS ka) k ∧
          kernelWeight certQ (kernAtomS ka) k ≤ (((certScale + qW : Nat) : ℝ) / (certScale : ℝ)) := by
        intro ka hka
        have hok := (List.all_eq_true.mp hatoms_ok) ka hka
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        have hbd := evalKernAtomBounds_sound (k := k) (hch_atoms ka hka)
        unfold evalKernAtomBounds at hbd
        have hle : k + certWBand ≤ ka.m := h1.trans hok.1.2
        simpa only [hle, ↓reduceIte] using hbd
      have hsum_div : (ch.atoms.map fun ka => (ka.V : ℝ) / (certVScale : ℝ)).sum =
          (ch.vSum : ℝ) / (certVScale : ℝ) := by
        rw [← hsum_vsum]
        have : ∀ l : List KernAtom, (l.map fun ka => (ka.V : ℝ) / (certVScale : ℝ)).sum =
            (l.map fun ka => (ka.V : ℝ)).sum / (certVScale : ℝ) := by
          intro l; induction l with
          | nil => simp
          | cons x r ihr => simp [ihr, add_div]
        exact this ch.atoms
      have hsum_lo : ((ch.vSum : ℝ) / (certVScale : ℝ)) * (((certScale - qW : Nat) : ℝ) / (certScale : ℝ)) ≤
          (ch.atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum := by
        rw [← hsum_div]
        exact const_le_list_sum_map_mul ch.atoms (fun ka => (ka.V : ℝ) / (certVScale : ℝ))
          (fun ka => kernelWeight certQ (kernAtomS ka) k) _
          (fun ka _ => div_nonneg (Nat.cast_nonneg _) hVR.le) (fun ka hka => (hterm_bd ka hka).1)
      have hsum_hi : (ch.atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ≤
          ((ch.vSum : ℝ) / (certVScale : ℝ)) * (((certScale + qW : Nat) : ℝ) / (certScale : ℝ)) := by
        rw [← hsum_div]
        exact list_sum_map_mul_le ch.atoms (fun ka => (ka.V : ℝ) / (certVScale : ℝ))
          (fun ka => kernelWeight certQ (kernAtomS ka) k) _
          (fun ka _ => div_nonneg (Nat.cast_nonneg _) hVR.le) (fun ka hka => (hterm_bd ka hka).2)
      have hrec := ih (fun x hx => hchunks x (List.mem_cons_of_mem _ hx))
        (accLo + ch.vSum * (certScale - qW)) (accHi + ch.vSum * (certScale + qW))
        (sumA + (ch.atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum)
        (by
          rw [Nat.cast_add, Nat.cast_mul, add_div, Nat.cast_mul,
            show (ch.vSum : ℝ) * ((certScale - qW : Nat) : ℝ) / ((certVScale : ℝ) * (certScale : ℝ)) =
              ((ch.vSum : ℝ) / (certVScale : ℝ)) * (((certScale - qW : Nat) : ℝ) / (certScale : ℝ)) by ring]
          rw [Nat.cast_mul] at hLo
          exact add_le_add hLo hsum_lo)
        (by
          rw [Nat.cast_add, Nat.cast_mul, add_div, Nat.cast_mul,
            show (ch.vSum : ℝ) * ((certScale + qW : Nat) : ℝ) / ((certVScale : ℝ) * (certScale : ℝ)) =
              ((ch.vSum : ℝ) / (certVScale : ℝ)) * (((certScale + qW : Nat) : ℝ) / (certScale : ℝ)) by ring]
          rw [Nat.cast_mul] at hHi
          exact add_le_add hHi hsum_hi)
      simpa only [add_assoc] using hrec
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ch.mMax + certWBand ≤ k
      · simp only [h2, ↓reduceIte]
        have hW_pos : 0 < certWBand := by unfold certWBand; norm_num
        have hterm_bd : ∀ ka ∈ ch.atoms,
            0 ≤ kernelWeight certQ (kernAtomS ka) k ∧
            kernelWeight certQ (kernAtomS ka) k ≤ (((8 * qW : Nat) : ℝ) / (certScale : ℝ)) := by
          intro ka hka
          have hok := (List.all_eq_true.mp hatoms_ok) ka hka
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          have hbd := evalKernAtomBounds_sound (k := k) (hch_atoms ka hka)
          unfold evalKernAtomBounds at hbd
          have hka_le : ka.m ≤ ch.mMax := hok.2
          have hn1 : ¬ (k + certWBand ≤ ka.m) := by omega
          have hle2 : ka.m + certWBand ≤ k := by omega
          simpa only [hn1, hle2, ↓reduceIte, Nat.cast_zero, zero_div] using hbd
        have hsum_lo : 0 ≤ (ch.atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum :=
          List.sum_nonneg fun x hx => by
            obtain ⟨ka, hka, rfl⟩ := List.mem_map.mp hx
            exact mul_nonneg (by positivity) (hterm_bd ka hka).1
        have hsum_div : (ch.atoms.map fun ka => (ka.V : ℝ) / (certVScale : ℝ)).sum =
            (ch.vSum : ℝ) / (certVScale : ℝ) := by
          rw [← hsum_vsum]
          have : ∀ l : List KernAtom, (l.map fun ka => (ka.V : ℝ) / (certVScale : ℝ)).sum =
              (l.map fun ka => (ka.V : ℝ)).sum / (certVScale : ℝ) := by
            intro l; induction l with
            | nil => simp
            | cons x r ihr => simp [ihr, add_div]
          exact this ch.atoms
        have hsum_hi : (ch.atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ≤
            ((ch.vSum : ℝ) / (certVScale : ℝ)) * (((8 * qW : Nat) : ℝ) / (certScale : ℝ)) := by
          rw [← hsum_div]
          exact list_sum_map_mul_le ch.atoms (fun ka => (ka.V : ℝ) / (certVScale : ℝ))
            (fun ka => kernelWeight certQ (kernAtomS ka) k) _
            (fun ka _ => div_nonneg (Nat.cast_nonneg _) hVR.le) (fun ka hka => (hterm_bd ka hka).2)
        have hrec := ih (fun x hx => hchunks x (List.mem_cons_of_mem _ hx))
          accLo (accHi + ch.vSum * (8 * qW))
          (sumA + (ch.atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum)
          (by linarith)
          (by
            rw [Nat.cast_add, Nat.cast_mul, add_div, Nat.cast_mul,
              show (ch.vSum : ℝ) * ((8 * qW : Nat) : ℝ) / ((certVScale : ℝ) * (certScale : ℝ)) =
                ((ch.vSum : ℝ) / (certVScale : ℝ)) * (((8 * qW : Nat) : ℝ) / (certScale : ℝ)) by ring]
            rw [Nat.cast_mul] at hHi
            exact add_le_add hHi hsum_hi)
        simpa only [add_assoc] using hrec
      · simp only [h2, ↓reduceIte]
        have hch_res := foldl_atoms_nu_sound k ch.atoms hch_atoms accLo accHi sumA hLo hHi
        set p' := ch.atoms.foldl (fun (a : Nat × Nat) ka =>
          let (hLo', hHi') := evalKernAtomBounds qPowTable qW k ka
          (a.1 + ka.V * hLo', a.2 + ka.V * hHi')) (accLo, accHi)
        have hrec := ih (fun x hx => hchunks x (List.mem_cons_of_mem _ hx))
          p'.1 p'.2
          (sumA + (ch.atoms.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum)
          hch_res.1 hch_res.2
        simpa only [add_assoc] using hrec

theorem evalNuBounds_sound (k : Nat) :
    let qt := qPowTable
    let qW := (listGetPair qt certWBand).2
    let res := evalNuBounds qt qW k
    (res.1 : ℝ) / ((certVScale * certScale : Nat) : ℝ) ≤ certC68a.nuHat k ∧
    certC68a.nuHat k ≤ (res.2 : ℝ) / ((certVScale * certScale : Nat) : ℝ) := by
  have h := foldl_chunks_nu_sound k certKernChunks (fun _ h => h) 0 0 0 (by simp) (by simp)
  rw [zero_add, ← certKernAtoms, ← certC68a_nuHat_eq] at h
  exact h

/-! ### 3. Soundness of `certNuCutHi` -/

theorem certNuCutHi_sound {k : Nat} (hk : certKCut ≤ k) :
    certC68a.nuHat k ≤
      ((certNuCutHi : ℝ) / ((certVScale * certScale : Nat) : ℝ)) * certQ ^ (k - certKCut) := by
  have hok := certNuCutHi_valid
  unfold checkNuCutHi at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hm_lt, htot_le⟩ := hok
  have hS_pos : 0 < certScale := certScale_pos
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr hS_pos
  have hVR : (0 : ℝ) < (certVScale : ℝ) := Nat.cast_pos.mpr certVScale_pos
  have hcDR : (0 : ℝ) < (certKernCDen : ℝ) := Nat.cast_pos.mpr certKernCDen_pos
  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
  set qLo := (certQNum * certScale) / certQDen
  set qHi := divCeil (certQNum * certScale) certQDen
  have hqLo : (qLo : ℝ) / (certScale : ℝ) ≤ certQ := by
    rw [certQ_eq]
    calc (qLo : ℝ) / (certScale : ℝ)
        ≤ ((certQNum * certScale : Nat) : ℝ) / (certQDen : ℝ) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
      _ = (certQNum : ℝ) / (certQDen : ℝ) := by push_cast; field_simp [hSR.ne', hqDR.ne']
  have hqHi : certQ ≤ (qHi : ℝ) / (certScale : ℝ) := by
    rw [certQ_eq]
    calc (certQNum : ℝ) / (certQDen : ℝ)
        = ((certQNum * certScale : Nat) : ℝ) / (certQDen : ℝ) / (certScale : ℝ) := by
            push_cast; field_simp [hSR.ne', hqDR.ne']
      _ ≤ (qHi : ℝ) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ (by exact_mod_cast hqDR)) hSR.le
  have hstep : ∀ (ka : KernAtom), ka ∈ certKernAtoms →
      kernelWeight certQ (kernAtomS ka) k ≤
        ((divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - ka.m)).2) ka.cNum : Nat) : ℝ) /
          (certScale : ℝ) * certQ ^ (k - certKCut) := by
    intro ka hka
    have hv := certKernAtom_valid hka
    have hlt_cut : ka.m < certKCut := lt_of_le_of_lt hv.1 hm_lt
    have hcN_pos : 0 < ka.cNum := Nat.pos_of_ne_zero fun h0 => by
      have hlt := hv.2.2; rw [h0, zero_mul] at hlt
      exact absurd hlt (not_lt.mpr (Nat.zero_le _))
    have hpb := (powBounds_sound (n := certKCut - ka.m) hS_pos (by
      have : certKCut < 2 ^ 24 := by unfold certKCut; norm_num
      omega) certQ_pos.le hqLo hqHi).2
    have hqm_pos : 0 < certQ ^ ka.m := pow_pos certQ_pos ka.m
    have hkw : kernelWeight certQ (kernAtomS ka) k ≤
        (2 * certQ ^ (certKCut - ka.m) / ((ka.cNum : ℝ) / (certKernCDen : ℝ))) * certQ ^ (k - certKCut) := by
      unfold kernelWeight kernAtomS
      have hnum : (1 + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m) * certQ ^ k ≤ 2 * certQ ^ k := by
        have h1 : ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m ≤ 1 := kernAtomS_le_one hka
        nlinarith [pow_pos certQ_pos k]
      have hpow : certQ ^ k = certQ ^ ka.m * certQ ^ (certKCut - ka.m) * certQ ^ (k - certKCut) := by
        rw [← pow_add, ← pow_add]; exact congrArg (certQ ^ ·) (by omega)
      have hden_ge : ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m ≤
          certQ ^ k + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m := by linarith [pow_pos certQ_pos k]
      have hcN_R : 0 < (ka.cNum : ℝ) := Nat.cast_pos.mpr hcN_pos
      calc (1 + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m) * certQ ^ k /
            (certQ ^ k + ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m)
          ≤ 2 * certQ ^ k / (((ka.cNum : ℝ) / (certKernCDen : ℝ)) * certQ ^ ka.m) :=
            div_le_div₀ (mul_nonneg (by norm_num) (pow_nonneg certQ_pos.le k))
              hnum (mul_pos (div_pos hcN_R hcDR) hqm_pos) hden_ge
        _ = (2 * certQ ^ (certKCut - ka.m) / ((ka.cNum : ℝ) / (certKernCDen : ℝ))) * certQ ^ (k - certKCut) := by
            rw [hpow]; field_simp [hqm_pos.ne', Nat.cast_ne_zero.mpr hcN_pos.ne', hcDR.ne']
    have hcoeff : 2 * certQ ^ (certKCut - ka.m) / ((ka.cNum : ℝ) / (certKernCDen : ℝ)) ≤
        ((divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - ka.m)).2) ka.cNum : Nat) : ℝ) /
          (certScale : ℝ) := by
      calc 2 * certQ ^ (certKCut - ka.m) / ((ka.cNum : ℝ) / (certKernCDen : ℝ))
          ≤ 2 * (((powBounds certScale qLo qHi (certKCut - ka.m)).2 : ℝ) / (certScale : ℝ)) /
              ((ka.cNum : ℝ) / (certKernCDen : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpb (by norm_num))
              (div_pos (Nat.cast_pos.mpr hcN_pos) hcDR).le
        _ = ((2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - ka.m)).2 : Nat) : ℝ) /
              (ka.cNum : ℝ) / (certScale : ℝ) := by
            push_cast; field_simp [hSR.ne', hcDR.ne', Nat.cast_ne_zero.mpr hcN_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (real_div_le_divCeil _ hcN_pos) hSR.le
    exact hkw.trans (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg certQ_pos.le _))
  -- Fold over chunks & atoms
  have hfold_atoms : ∀ (as : List KernAtom) (acc : Nat),
      (∀ ka ∈ as, ka ∈ certKernAtoms) →
      (as.map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ≤
        (((as.foldl (fun a ka =>
          if ka.m < certKCut then
            let (_, qdHi) := powBounds certScale qLo qHi (certKCut - ka.m)
            a + ka.V * divCeil (2 * certKernCDen * qdHi) ka.cNum
          else a + 0) acc - acc : Nat) : ℝ) / ((certVScale * certScale : Nat) : ℝ)) *
          certQ ^ (k - certKCut) := by
    intro as
    induction as with
    | nil => intro acc _; simp
    | cons ka rest ih =>
      intro acc hmem
      have hka_mem : ka ∈ certKernAtoms := hmem ka List.mem_cons_self
      have hlt_cut : ka.m < certKCut := lt_of_le_of_lt (certKernAtom_valid hka_mem).1 hm_lt
      simp only [List.foldl_cons, hlt_cut, ↓reduceIte, List.map_cons, List.sum_cons]
      set term := ka.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - ka.m)).2) ka.cNum
      have hmono : ∀ (bs : List KernAtom) (b0 : Nat),
          b0 ≤ bs.foldl (fun a x => if x.m < certKCut then
            a + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
            else a + 0) b0 := by
        intro bs; induction bs with
        | nil => intro b0; exact le_rfl
        | cons x r ihr => intro b0; simp only [List.foldl_cons]; split_ifs <;> exact (by omega : b0 ≤ _).trans (ihr _)
      have hadd_sub : ∀ (bs : List KernAtom) (b0 : Nat),
          bs.foldl (fun a x => if x.m < certKCut then
            a + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
            else a + 0) (b0 + term) =
          term + bs.foldl (fun a x => if x.m < certKCut then
            a + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
            else a + 0) b0 := by
        intro bs; induction bs with
        | nil => intro b0; dsimp only [List.foldl_nil]; omega
        | cons x r ihr =>
          intro b0; simp only [List.foldl_cons]
          split_ifs
          · rw [show b0 + term + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum =
                (b0 + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum) + term by omega]
            exact ihr _
          · rw [show b0 + term + 0 = (b0 + 0) + term by omega]; exact ihr _
      have hsub_eq : rest.foldl (fun a x => if x.m < certKCut then
            a + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
            else a + 0) (acc + term) - acc =
          term + (rest.foldl (fun a x => if x.m < certKCut then
            a + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
            else a + 0) acc - acc) := by
        rw [hadd_sub rest acc]; have := hmono rest acc; omega
      have h1 := hstep ka hka_mem
      have h1' : ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k ≤
          ((term : ℝ) / ((certVScale * certScale : Nat) : ℝ)) * certQ ^ (k - certKCut) := by
        calc ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k
            ≤ ((ka.V : ℝ) / (certVScale : ℝ)) *
                (((divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - ka.m)).2) ka.cNum : Nat) : ℝ) /
                  (certScale : ℝ) * certQ ^ (k - certKCut)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((term : ℝ) / ((certVScale * certScale : Nat) : ℝ)) * certQ ^ (k - certKCut) := by
              dsimp only [term]; push_cast; ring
      have hr := ih acc (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      rw [hsub_eq]; push_cast at h1' hr ⊢; rw [add_div, add_mul]
      exact add_le_add h1' hr
  have hfold_chunks : ∀ (cs : List KernChunk) (acc : Nat),
      (∀ ch ∈ cs, ch ∈ certKernChunks) →
      ((cs.flatMap (·.atoms)).map fun ka => ((ka.V : ℝ) / (certVScale : ℝ)) * kernelWeight certQ (kernAtomS ka) k).sum ≤
        (((cs.foldl (fun a ch => ch.atoms.foldl (fun b ka =>
          if ka.m < certKCut then
            let (_, qdHi) := powBounds certScale qLo qHi (certKCut - ka.m)
            b + ka.V * divCeil (2 * certKernCDen * qdHi) ka.cNum
          else b + 0) a) acc - acc : Nat) : ℝ) / ((certVScale * certScale : Nat) : ℝ)) *
          certQ ^ (k - certKCut) := by
    intro cs
    induction cs with
    | nil => intro acc _; simp
    | cons ch rest ih =>
      intro acc hcs
      have hch_mem : ch ∈ certKernChunks := hcs ch List.mem_cons_self
      have ha_ok : ∀ ka ∈ ch.atoms, ka ∈ certKernAtoms := fun ka hka =>
        List.mem_flatMap.mpr ⟨ch, hch_mem, hka⟩
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.foldl_cons]
      set acc1 := ch.atoms.foldl (fun b ka =>
        if ka.m < certKCut then
          let (_, qdHi) := powBounds certScale qLo qHi (certKCut - ka.m)
          b + ka.V * divCeil (2 * certKernCDen * qdHi) ka.cNum
        else b + 0) acc
      have hmono_a : ∀ (as : List KernAtom) (b0 : Nat),
          b0 ≤ as.foldl (fun a x => if x.m < certKCut then
            a + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
            else a + 0) b0 := by
        intro as; induction as with
        | nil => intro b0; exact le_rfl
        | cons x r ihr => intro b0; simp only [List.foldl_cons]; split_ifs <;> exact (by omega : b0 ≤ _).trans (ihr _)
      have hmono_c : ∀ (ds : List KernChunk) (b0 : Nat),
          b0 ≤ ds.foldl (fun a c => c.atoms.foldl (fun b x => if x.m < certKCut then
            b + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
            else b + 0) a) b0 := by
        intro ds; induction ds with
        | nil => intro b0; exact le_rfl
        | cons c r ihr => intro b0; simp only [List.foldl_cons]; exact (hmono_a c.atoms b0).trans (ihr _)
      have h1 := hfold_atoms ch.atoms acc ha_ok
      have h2 := ih acc1 (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
      set acc2 := rest.foldl (fun a c => c.atoms.foldl (fun b x => if x.m < certKCut then
        b + x.V * divCeil (2 * certKernCDen * (powBounds certScale qLo qHi (certKCut - x.m)).2) x.cNum
        else b + 0) a) acc1
      have hle1 : acc ≤ acc1 := hmono_a ch.atoms acc
      have hle2 : acc1 ≤ acc2 := hmono_c rest acc1
      have heq_sub : acc2 - acc = (acc1 - acc) + (acc2 - acc1) := by omega
      rw [heq_sub]; push_cast at h1 h2 ⊢; rw [add_div, add_mul]
      exact add_le_add h1 h2
  have hmain := hfold_chunks certKernChunks 0 (fun _ h => h)
  rw [Nat.sub_zero, ← certKernAtoms, ← certC68a_nuHat_eq] at hmain
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr htot_le) (by positivity))
    (pow_nonneg certQ_pos.le _))

/-! ### 4. Soundness of `checkLowStep`, `checkLowRun`, `checkLowSlice`, and `low_degrees_valid` -/

private lemma phiInf_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : phiInf q 1 = 0 := by
  have ht := phiInf_tendsto_partial hq0 hq1 zero_le_one
  have hev : ∀ᶠ N in Filter.atTop, (∏ n ∈ Finset.range N, (1 - 1 * q ^ n) / (1 + 1 * q ^ n)) = 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by simp)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

lemma foldl_rad_low_sound (k : Nat) (st : List (RadAtom × Nat × Nat)) (sumA sumB : ℝ)
    (aLo bHiS : Nat)
    (hvalid : ∀ entry ∈ st, entry.1 ∈ certRadAtoms ∧
      (entry.2.1 : ℝ) / (certScale : ℝ) ≤ ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ k ∧
      ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ k ≤ (entry.2.2 : ℝ) / (certScale : ℝ))
    (hALo : (aLo : ℝ) / ((certWScale * certScale : Nat) : ℝ) ≤ sumA)
    (hBHi : sumB ≤ (bHiS : ℝ) / ((certWScale * certScale * certScale : Nat) : ℝ)) :
    let res := st.foldl (fun (p : Nat × Nat) (entry : RadAtom × Nat × Nat) =>
      (p.1 + entry.1.W * entry.2.1, p.2 + entry.1.W * entry.1.bHi * entry.2.2)) (aLo, bHiS)
    (res.1 : ℝ) / ((certWScale * certScale : Nat) : ℝ) ≤
      sumA + (st.map fun entry =>
        ((entry.1.W : ℝ) / (certWScale : ℝ)) * ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ k).sum ∧
    sumB + (st.map fun entry =>
        ((entry.1.W : ℝ) / (certWScale : ℝ)) *
          betaTheta certC ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) *
          ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ k).sum ≤
      (res.2 : ℝ) / ((certWScale * certScale * certScale : Nat) : ℝ) := by
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hWSR : (0 : ℝ) < (certWScale : ℝ) := Nat.cast_pos.mpr certWScale_pos
  have hc0 : 0 < certC := certGlobalGeom_sound.1
  have hc1 : certC < 1 := certGlobalGeom_sound.2.1
  induction st generalizing aLo bHiS sumA sumB with
  | nil => simpa using And.intro hALo hBHi
  | cons e rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨he_mem, he_lo, he_hi⟩ := hvalid e List.mem_cons_self
    have hprop := certRadAtoms_valid_props e.1 he_mem
    have hbeta_le : betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ≤ (e.1.bHi : ℝ) / (certScale : ℝ) := by
      by_cases hqeq : e.1.tNum * certQDen = certQNum * e.1.tDen
      · have h1 : (certScale : ℝ) ≤ (e.1.bHi : ℝ) := hprop.2.2.2.1 hqeq
        have hqeqR : ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) = certC ^ 2 := by
          have htDR : (0 : ℝ) < (e.1.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
          have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
          rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq]
          rw [div_eq_div_iff htDR.ne' hqDR.ne']; exact_mod_cast hqeq
        have hsig0 : sigmaTheta certC (certC ^ 2) = 0 := by
          unfold sigmaTheta
          have hq_eq : certQ = certC ^ 2 := rfl
          rw [div_self (pow_ne_zero 2 hc0.ne'), ← hq_eq, phiInf_one certQ_pos.le certQ_lt_one]
          ring
        have hble1 : betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ≤ 1 := by
          rw [hqeqR]; unfold betaTheta; rw [hsig0]; norm_num
        exact hble1.trans ((one_le_div hSR).mpr h1)
      · exact hprop.2.2.2.2.1 hqeq
    have hALo' : ((aLo + e.1.W * e.2.1 : Nat) : ℝ) / ((certWScale * certScale : Nat) : ℝ) ≤
        sumA + ((e.1.W : ℝ) / (certWScale : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k := by
      push_cast at hALo ⊢; rw [add_div,
        show (e.1.W : ℝ) * (e.2.1 : ℝ) / ((certWScale : ℝ) * (certScale : ℝ)) =
          ((e.1.W : ℝ) / (certWScale : ℝ)) * ((e.2.1 : ℝ) / (certScale : ℝ)) by ring]
      exact add_le_add hALo (mul_le_mul_of_nonneg_left he_lo (div_nonneg (Nat.cast_nonneg _) hWSR.le))
    have hBHi' : sumB + ((e.1.W : ℝ) / (certWScale : ℝ)) *
          betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) *
          ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k ≤
        ((bHiS + e.1.W * e.1.bHi * e.2.2 : Nat) : ℝ) / ((certWScale * certScale * certScale : Nat) : ℝ) := by
      push_cast; rw [add_div,
        show (e.1.W : ℝ) * (e.1.bHi : ℝ) * (e.2.2 : ℝ) / ((certWScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) =
          ((e.1.W : ℝ) / (certWScale : ℝ)) * ((e.1.bHi : ℝ) / (certScale : ℝ)) * ((e.2.2 : ℝ) / (certScale : ℝ)) by ring]
      have ht_nn : 0 ≤ ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k := by positivity
      have hb_nn : 0 ≤ betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) := by
        unfold betaTheta
        have hsig0 : 0 ≤ sigmaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) := by
          unfold sigmaTheta
          have h1 : 0 ≤ (1 - (e.1.tNum : ℝ) / (e.1.tDen : ℝ)) / (1 + (e.1.tNum : ℝ) / (e.1.tDen : ℝ)) :=
            div_nonneg (by linarith [hprop.2.2.1, certGlobalGeom_sound.2.2.2.1]) (by positivity)
          have hp0 : 0 < phiInf (certC ^ 2) certC := phiInf_pos certQ_pos.le certQ_lt_one hc0.le hc1
          have hp1 : 0 ≤ phiInf (certC ^ 2) (certC ^ 2 * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ))) :=
            (phiInf_pos certQ_pos.le certQ_lt_one (by positivity) (by nlinarith [hprop.2.2.1, certGlobalGeom_sound.2.2.2.1, certQ_lt_one])).le
          have hp2 : 0 ≤ phiInf (certC ^ 2) (certC ^ 2 / ((e.1.tNum : ℝ) / (e.1.tDen : ℝ))) := by
            by_cases hqeq : e.1.tNum * certQDen = certQNum * e.1.tDen
            · have hqeqR : (e.1.tNum : ℝ) / (e.1.tDen : ℝ) = certC ^ 2 := by
                have htDR : (0 : ℝ) < (e.1.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
                have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
                rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq]
                rw [div_eq_div_iff htDR.ne' hqDR.ne']; exact_mod_cast hqeq
              rw [hqeqR, div_self (pow_ne_zero 2 hc0.ne')]
              have hq_eq : certQ = certC ^ 2 := rfl
              rw [← hq_eq, phiInf_one certQ_pos.le certQ_lt_one]
            · have hgt : certC ^ 2 < (e.1.tNum : ℝ) / (e.1.tDen : ℝ) :=
                lt_of_le_of_ne hprop.2.1 fun heq => hqeq (by
                  have htDR : (0 : ℝ) < (e.1.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
                  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
                  rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq] at heq
                  exact_mod_cast ((div_eq_div_iff hqDR.ne' htDR.ne').mp heq).symm)
              have hq_eq : certQ = certC ^ 2 := rfl
              have hgt' : certQ < (e.1.tNum : ℝ) / (e.1.tDen : ℝ) := hq_eq ▸ hgt
              rw [← hq_eq]
              exact (phiInf_pos certQ_pos.le certQ_lt_one
                (div_nonneg certQ_pos.le (certQ_pos.trans hgt').le)
                ((div_lt_one (certQ_pos.trans hgt')).mpr hgt')).le
          exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h1) hp1) hp2
        exact div_nonneg (by
          have : sigmaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ≤ 1 := by
            by_cases hqeq : e.1.tNum * certQDen = certQNum * e.1.tDen
            · have : (e.1.tNum : ℝ) / (e.1.tDen : ℝ) = certC ^ 2 := by
                have htDR : (0 : ℝ) < (e.1.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
                have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
                rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq]
                rw [div_eq_div_iff htDR.ne' hqDR.ne']; exact_mod_cast hqeq
              rw [this]; unfold sigmaTheta
              have hq_eq : certQ = certC ^ 2 := rfl
              rw [div_self (pow_ne_zero 2 hc0.ne'), ← hq_eq, phiInf_one certQ_pos.le certQ_lt_one]
              norm_num
            · have hq_eq : certQ = certC ^ 2 := rfl
              have hgt : certC ^ 2 < (e.1.tNum : ℝ) / (e.1.tDen : ℝ) :=
                lt_of_le_of_ne hprop.2.1 fun heq => hqeq (by
                  have htDR : (0 : ℝ) < (e.1.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
                  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos
                  rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq] at heq
                  exact_mod_cast ((div_eq_div_iff hqDR.ne' htDR.ne').mp heq).symm)
              have ht1 : (e.1.tNum : ℝ) / (e.1.tDen : ℝ) < 1 := lt_of_le_of_lt hprop.2.2.1 certGlobalGeom_sound.2.2.2.1
              have hκ1 : phiInf (certC ^ 2) certC ^ 2 ≤ 1 := by
                have h1 := (phiInf_enclosure certQ_pos.le certQ_lt_one hc0.le hc1 0).2
                simp only [Finset.prod_range_zero] at h1
                rw [← hq_eq]
                nlinarith [phiInf_pos certQ_pos.le certQ_lt_one hc0.le hc1]
              have hr1 : (1 - (e.1.tNum : ℝ) / (e.1.tDen : ℝ)) / (1 + (e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ≤ 1 := by
                rw [div_le_one (by linarith [hq_eq ▸ certQ_pos, hgt])]; linarith [hq_eq ▸ certQ_pos, hgt]
              have hprod_lt1 : certQ * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) < 1 := by
                nlinarith [certQ_pos, certQ_lt_one, ht1, hq_eq ▸ hgt]
              have hp1 : phiInf (certC ^ 2) (certC ^ 2 * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ))) ≤ 1 := by
                rw [← hq_eq]
                simpa using (phiInf_enclosure certQ_pos.le certQ_lt_one
                  (mul_nonneg certQ_pos.le (by linarith [hq_eq ▸ certQ_pos, hgt])) hprod_lt1 0).2
              have hgt' : certQ < (e.1.tNum : ℝ) / (e.1.tDen : ℝ) := hq_eq ▸ hgt
              have hp2 : phiInf (certC ^ 2) (certC ^ 2 / ((e.1.tNum : ℝ) / (e.1.tDen : ℝ))) ≤ 1 := by
                rw [← hq_eq]
                simpa using (phiInf_enclosure certQ_pos.le certQ_lt_one
                  (div_nonneg certQ_pos.le (certQ_pos.trans hgt').le)
                  ((div_lt_one (certQ_pos.trans hgt')).mpr hgt') 0).2
              have hp10 := phiInf_pos certQ_pos.le certQ_lt_one
                (mul_nonneg certQ_pos.le (certQ_pos.trans hgt').le) hprod_lt1
              have hp20 := phiInf_pos certQ_pos.le certQ_lt_one
                (div_nonneg certQ_pos.le (certQ_pos.trans hgt').le)
                ((div_lt_one (certQ_pos.trans hgt')).mpr hgt')
              rw [hq_eq] at hp10 hp20
              have hr0 : 0 ≤ (1 - (e.1.tNum : ℝ) / (e.1.tDen : ℝ)) / (1 + (e.1.tNum : ℝ) / (e.1.tDen : ℝ)) :=
                div_nonneg (by linarith) (by linarith [certQ_pos.trans hgt'])
              calc phiInf (certC ^ 2) certC ^ 2 * ((1 - (e.1.tNum : ℝ) / (e.1.tDen : ℝ)) / (1 + (e.1.tNum : ℝ) / (e.1.tDen : ℝ))) *
                    phiInf (certC ^ 2) (certC ^ 2 * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ))) *
                    phiInf (certC ^ 2) (certC ^ 2 / ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)))
                  ≤ (1 * 1) * (1 * 1) := by
                      have ha := mul_le_mul hκ1 hr1 hr0 zero_le_one
                      have hb := mul_le_mul hp1 hp2 hp20.le zero_le_one
                      rw [mul_assoc]; exact mul_le_mul ha hb (mul_nonneg hp10.le hp20.le) (by norm_num)
                _ = 1 := by norm_num
          linarith) (by linarith)
      have hterm : ((e.1.W : ℝ) / (certWScale : ℝ)) * betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) *
            ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k ≤
          ((e.1.W : ℝ) / (certWScale : ℝ)) * ((e.1.bHi : ℝ) / (certScale : ℝ)) * ((e.2.2 : ℝ) / (certScale : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbeta_le (div_nonneg (Nat.cast_nonneg _) hWSR.le)) he_hi ht_nn
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hWSR.le) (div_nonneg (Nat.cast_nonneg _) hSR.le))
      push_cast at hBHi ⊢; exact add_le_add hBHi hterm
    have hrec := ih
      (sumA + ((e.1.W : ℝ) / (certWScale : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k)
      (sumB + ((e.1.W : ℝ) / (certWScale : ℝ)) * betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) *
        ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k)
      (aLo + e.1.W * e.2.1) (bHiS + e.1.W * e.1.bHi * e.2.2)
      (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hALo' hBHi'
    simpa only [add_assoc] using hrec

lemma checkLowStep_sound {k RLo RHi : Nat} {st : List (RadAtom × Nat × Nat)}
    (hst_map : st.map (·.1) = certRadAtoms)
    (hst_bd : ∀ entry ∈ st,
      (entry.2.1 : ℝ) / (certScale : ℝ) ≤ ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ k ∧
      ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ k ≤ (entry.2.2 : ℝ) / (certScale : ℝ))
    (hRLo : (RLo : ℝ) / (certScale : ℝ) ≤ certR ^ (k + 1))
    (hRHi : certR ^ (k + 1) ≤ (RHi : ℝ) / (certScale : ℝ))
    (hok : checkLowStep qPowTable (listGetPair qPowTable certWBand).2 k st RLo RHi = true) :
    certC68a.tau k ≤ (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) + certC68a.nuHat k ∧
    (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) +
      certC68a.nuHat k ≤ certC68a.JLower k + certC68a.tau k := by
  unfold checkLowStep at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hokA, hokB⟩ := hok
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hVR : (0 : ℝ) < (certVScale : ℝ) := Nat.cast_pos.mpr certVScale_pos
  have hWSR : (0 : ℝ) < (certWScale : ℝ) := Nat.cast_pos.mpr certWScale_pos
  have hgDR : (0 : ℝ) < (certGammaDen : ℝ) := Nat.cast_pos.mpr certGammaDen_pos
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos
  have hRN_lt : certRNum < certRDen := certRNum_lt_RDen
  have hnu := evalNuBounds_sound k
  have hrad := foldl_rad_low_sound k st 0 0 0 0
    (fun e he => ⟨by rw [← hst_map]; exact List.mem_map_of_mem he, hst_bd e he⟩)
    (by simp) (by simp)
  have hradA_eq : (st.map fun e => ((e.1.W : ℝ) / (certWScale : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k).sum =
      ∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k := by
    have h1 : (st.map fun e => ((e.1.W : ℝ) / (certWScale : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k) =
        ((st.map (·.1)).map fun r => ((r.W : ℝ) / (certWScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k) := by
      simp [List.map_map, Function.comp_def]
    rw [h1, hst_map, ← List.sum_ofFn]
    rfl
  have hradB_eq : (st.map fun e => ((e.1.W : ℝ) / (certWScale : ℝ)) *
        betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k).sum =
      ∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k := by
    have h1 : (st.map fun e => ((e.1.W : ℝ) / (certWScale : ℝ)) *
          betaTheta certC ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ k) =
        ((st.map (·.1)).map fun r => ((r.W : ℝ) / (certWScale : ℝ)) *
          betaTheta certC ((r.tNum : ℝ) / (r.tDen : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k) := by
      simp [List.map_map, Function.comp_def]
    rw [h1, hst_map, ← List.sum_ofFn]
    rfl
  set nu := evalNuBounds qPowTable (listGetPair qPowTable certWBand).2 k
  set rad := st.foldl (fun (p : Nat × Nat) (e : RadAtom × Nat × Nat) =>
    (p.1 + e.1.W * e.2.1, p.2 + e.1.W * e.1.bHi * e.2.2)) (0, 0)
  constructor
  · unfold HybridCert.tau
    change certR ^ (k + 1) / ((k : ℝ) + 1) ≤ _
    rw [div_le_iff₀ (by positivity)]
    have hA_R : (RHi : ℝ) * (certVScale : ℝ) ≤
        ((k : ℝ) + 1) * ((rad.1 : ℝ) * (certVRatio : ℝ) + (nu.1 : ℝ)) := by exact_mod_cast hokA
    have hdiv : (RHi : ℝ) / (certScale : ℝ) ≤
        ((k : ℝ) + 1) * ((rad.1 : ℝ) / ((certWScale * certScale : Nat) : ℝ) +
          (nu.1 : ℝ) / ((certVScale * certScale : Nat) : ℝ)) := by
      rw [show (rad.1 : ℝ) / ((certWScale * certScale : Nat) : ℝ) +
          (nu.1 : ℝ) / ((certVScale * certScale : Nat) : ℝ) =
        ((rad.1 : ℝ) * (certVRatio : ℝ) + (nu.1 : ℝ)) / ((certVScale : ℝ) * (certScale : ℝ)) by
          rw [certVRatio_eq]; push_cast; field_simp [hVR.ne', hWSR.ne', hSR.ne']]
      rw [mul_div_assoc', div_le_div_iff₀ hSR (mul_pos hVR hSR)]
      nlinarith
    have hrad_lo : (rad.1 : ℝ) / ((certWScale * certScale : Nat) : ℝ) ≤
        ∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k := by
      simpa only [zero_add, hradA_eq] using hrad.1
    calc certR ^ (k + 1) ≤ (RHi : ℝ) / (certScale : ℝ) := hRHi
      _ ≤ ((k : ℝ) + 1) * ((rad.1 : ℝ) / ((certWScale * certScale : Nat) : ℝ) +
            (nu.1 : ℝ) / ((certVScale * certScale : Nat) : ℝ)) := hdiv
      _ ≤ ((k : ℝ) + 1) * ((∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) +
            certC68a.nuHat k) := mul_le_mul_of_nonneg_left (add_le_add hrad_lo hnu.1) (by positivity)
      _ = _ := by ring
  · have hB_R : ((certGammaDen * certRDen * (k + 1) * (k + 2) * (rad.2 * certVRatio + nu.2 * certScale) : Nat) : ℝ) ≤
        ((certGammaNum * certRDen * certVScale * (certScale * certScale) +
          RLo * certVScale * certScale * ((k + 2) * (certGammaDen - certGammaNum) * certRDen +
            certGammaNum * (k + 1) * certRNum) : Nat) : ℝ) := by exact_mod_cast hokB
    have hrad_hi : (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) ≤
        (rad.2 : ℝ) / ((certWScale * certScale * certScale : Nat) : ℝ) := by
      simpa only [zero_add, hradB_eq] using hrad.2
    have hsum_hi : (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) +
          certC68a.nuHat k ≤
        ((rad.2 : ℝ) * (certVRatio : ℝ) + (nu.2 : ℝ) * (certScale : ℝ)) /
          ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) := by
      refine (add_le_add hrad_hi hnu.2).trans_eq ?_
      rw [certVRatio_eq]; push_cast; field_simp [hVR.ne', hWSR.ne', hSR.ne']; ring
    have hgam_le : certC68a.γR = (certGammaNum : ℝ) / (certGammaDen : ℝ) := rfl
    have hg_lt : certGammaNum < certGammaDen := by
      have := certGlobalGeom_sound.2.2.2.2.2.2.1
      exact_mod_cast (div_lt_one hgDR).mp this
    have hmu_ge : ((certGammaNum * certRDen * certVScale * (certScale * certScale) +
          RLo * certVScale * certScale * ((k + 2) * (certGammaDen - certGammaNum) * certRDen +
            certGammaNum * (k + 1) * certRNum) : Nat) : ℝ) /
          ((certGammaDen : ℝ) * (certRDen : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
            ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ))) ≤ certC68a.JLower k + certC68a.tau k := by
      unfold HybridCert.JLower HybridCert.tau
      change _ ≤ ((certGammaNum : ℝ) / (certGammaDen : ℝ)) *
          (1 - certR ^ (k + 1) * (((k : ℝ) + 2) - ((k : ℝ) + 1) * certR)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        certR ^ (k + 1) / ((k : ℝ) + 1)
      have hR_eq : certR = (certRNum : ℝ) / (certRDen : ℝ) := rfl
      have hcoef_nn : 0 ≤ (1 - (certGammaNum : ℝ) / (certGammaDen : ℝ)) / ((k : ℝ) + 1) +
          ((certGammaNum : ℝ) / (certGammaDen : ℝ)) * certR / ((k : ℝ) + 2) := by
        have h1 : (certGammaNum : ℝ) / (certGammaDen : ℝ) < 1 := certGlobalGeom_sound.2.2.2.2.2.2.1
        have h2 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
        positivity
      have hrewrite : ((certGammaNum : ℝ) / (certGammaDen : ℝ)) *
          (1 - certR ^ (k + 1) * (((k : ℝ) + 2) - ((k : ℝ) + 1) * certR)) /
            (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
        certR ^ (k + 1) / ((k : ℝ) + 1) =
          ((certGammaNum : ℝ) / (certGammaDen : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
          certR ^ (k + 1) * ((1 - (certGammaNum : ℝ) / (certGammaDen : ℝ)) / ((k : ℝ) + 1) +
            ((certGammaNum : ℝ) / (certGammaDen : ℝ)) * certR / ((k : ℝ) + 2)) := by
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]; ring
      rw [hrewrite]
      calc _ = ((certGammaNum : ℝ) / (certGammaDen : ℝ)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
              ((RLo : ℝ) / (certScale : ℝ)) *
                ((1 - (certGammaNum : ℝ) / (certGammaDen : ℝ)) / ((k : ℝ) + 1) +
                  ((certGammaNum : ℝ) / (certGammaDen : ℝ)) * certR / ((k : ℝ) + 2)) := by
            rw [hR_eq]; push_cast
            rw [Nat.cast_sub hg_lt.le]
            field_simp [hgDR.ne', hRDR.ne', hVR.ne', hSR.ne',
              show (k : ℝ) + 1 ≠ 0 by positivity, show (k : ℝ) + 2 ≠ 0 by positivity]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hRLo hcoef_nn)
    refine hsum_hi.trans (le_trans ?_ hmu_ge)
    have hden_pos : 0 < (certGammaDen : ℝ) * (certRDen : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
        ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hmul : ((rad.2 : ℝ) * (certVRatio : ℝ) + (nu.2 : ℝ) * (certScale : ℝ)) /
          ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) *
          ((certGammaDen : ℝ) * (certRDen : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) *
            ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ))) =
        ((certGammaDen * certRDen * (k + 1) * (k + 2) * (rad.2 * certVRatio + nu.2 * certScale) : Nat) : ℝ) := by
      push_cast; field_simp [hVR.ne', hSR.ne']
    rw [hmul]; exact hB_R

lemma checkLowRun_sound (len : Nat) :
    ∀ (kStart RLo RHi : Nat) (st : List (RadAtom × Nat × Nat)),
      st.map (·.1) = certRadAtoms →
      (∀ entry ∈ st,
        (entry.2.1 : ℝ) / (certScale : ℝ) ≤ ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ kStart ∧
        ((entry.1.tNum : ℝ) / (entry.1.tDen : ℝ)) ^ kStart ≤ (entry.2.2 : ℝ) / (certScale : ℝ)) →
      (RLo : ℝ) / (certScale : ℝ) ≤ certR ^ (kStart + 1) →
      certR ^ (kStart + 1) ≤ (RHi : ℝ) / (certScale : ℝ) →
      checkLowRun qPowTable (listGetPair qPowTable certWBand).2 len kStart st RLo RHi = true →
      ∀ k : Nat, kStart ≤ k → k < kStart + len →
        certC68a.tau k ≤ (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) + certC68a.nuHat k ∧
        (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) +
          certC68a.nuHat k ≤ certC68a.JLower k + certC68a.tau k := by
  induction len with
  | zero => intro _ _ _ _ _ _ _ _ _ k h1 h2; omega
  | succ n ih =>
    intro kStart RLo RHi st hmap hbd hRLo hRHi hok k h1 h2
    unfold checkLowRun at hok
    simp only [Bool.and_eq_true] at hok
    by_cases heq : k = kStart
    · subst heq; exact checkLowStep_sound hmap hbd hRLo hRHi hok.1
    · have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos
      have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
      have hstep_map : (radStep st).map (·.1) = certRadAtoms := by
        unfold radStep; rw [List.map_map]; simpa [Function.comp_def] using hmap
      have hstep_bd : ∀ e' ∈ radStep st,
          (e'.2.1 : ℝ) / (certScale : ℝ) ≤ ((e'.1.tNum : ℝ) / (e'.1.tDen : ℝ)) ^ (kStart + 1) ∧
          ((e'.1.tNum : ℝ) / (e'.1.tDen : ℝ)) ^ (kStart + 1) ≤ (e'.2.2 : ℝ) / (certScale : ℝ) := by
        intro e' he'
        unfold radStep at he'
        obtain ⟨e, he_mem, rfl⟩ := List.mem_map.mp he'
        have hprop := certRadAtoms_valid_props e.1 (by rw [← hmap]; exact List.mem_map_of_mem he_mem)
        have htDR : (0 : ℝ) < (e.1.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
        obtain ⟨hlo, hhi⟩ := hbd e he_mem
        rw [pow_succ]
        constructor
        · calc (((e.2.1 * e.1.tNum) / e.1.tDen : Nat) : ℝ) / (certScale : ℝ)
              ≤ ((e.2.1 * e.1.tNum : Nat) : ℝ) / (e.1.tDen : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
            _ = ((e.2.1 : ℝ) / (certScale : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) := by push_cast; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)
        · calc ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) ^ kStart * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ))
              ≤ ((e.2.2 : ℝ) / (certScale : ℝ)) * ((e.1.tNum : ℝ) / (e.1.tDen : ℝ)) :=
                mul_le_mul_of_nonneg_right hhi (by positivity)
            _ = ((e.2.2 * e.1.tNum : Nat) : ℝ) / (e.1.tDen : ℝ) / (certScale : ℝ) := by push_cast; ring
            _ ≤ ((divCeil (e.2.2 * e.1.tNum) e.1.tDen : Nat) : ℝ) / (certScale : ℝ) :=
                div_le_div_of_nonneg_right (real_div_le_divCeil _ hprop.1) hSR.le
      have hRLo' : (((RLo * certRNum) / certRDen : Nat) : ℝ) / (certScale : ℝ) ≤ certR ^ (kStart + 1 + 1) := by
        rw [pow_succ]
        calc (((RLo * certRNum) / certRDen : Nat) : ℝ) / (certScale : ℝ)
            ≤ ((RLo * certRNum : Nat) : ℝ) / (certRDen : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
          _ = ((RLo : ℝ) / (certScale : ℝ)) * certR := by unfold certR; push_cast; ring
          _ ≤ certR ^ (kStart + 1) * certR := mul_le_mul_of_nonneg_right hRLo (certQ_pos.le.trans certGlobalGeom_sound.2.2.1.le)
      have hRHi' : certR ^ (kStart + 1 + 1) ≤ ((divCeil (RHi * certRNum) certRDen : Nat) : ℝ) / (certScale : ℝ) := by
        rw [pow_succ]
        calc certR ^ (kStart + 1) * certR
            ≤ ((RHi : ℝ) / (certScale : ℝ)) * certR := mul_le_mul_of_nonneg_right hRHi (certQ_pos.le.trans certGlobalGeom_sound.2.2.1.le)
          _ = ((RHi * certRNum : Nat) : ℝ) / (certRDen : ℝ) / (certScale : ℝ) := by unfold certR; push_cast; ring
          _ ≤ ((divCeil (RHi * certRNum) certRDen : Nat) : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (real_div_le_divCeil _ (by exact_mod_cast hRDR)) hSR.le
      exact ih (kStart + 1) ((RLo * certRNum) / certRDen) (divCeil (RHi * certRNum) certRDen)
        (radStep st) hstep_map hstep_bd hRLo' hRHi' hok.2 k (by omega) (by omega)

lemma checkLowSlice_sound {kStart len : Nat} (hks : kStart + 1 < 2 ^ 24)
    (hok : checkLowSlice kStart len = true) :
    ∀ k : Nat, kStart ≤ k → k < kStart + len →
      certC68a.tau k ≤ (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) + certC68a.nuHat k ∧
      (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) +
        certC68a.nuHat k ≤ certC68a.JLower k + certC68a.tau k := by
  unfold checkLowSlice at hok
  have hS_pos : 0 < certScale := certScale_pos
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr hS_pos
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos
  have hR_pb := powBounds_sound (n := kStart + 1) hS_pos hks (certQ_pos.le.trans certGlobalGeom_sound.2.2.1.le)
    (by
      calc (((certRNum * certScale) / certRDen : Nat) : ℝ) / (certScale : ℝ)
          ≤ ((certRNum * certScale : Nat) : ℝ) / (certRDen : ℝ) / (certScale : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = certR := by unfold certR; push_cast; field_simp [hSR.ne', hRDR.ne'])
    (by
      calc certR = ((certRNum * certScale : Nat) : ℝ) / (certRDen : ℝ) / (certScale : ℝ) := by
            unfold certR; push_cast; field_simp [hSR.ne', hRDR.ne']
        _ ≤ ((divCeil (certRNum * certScale) certRDen : Nat) : ℝ) / (certScale : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_divCeil _ (by exact_mod_cast hRDR)) hSR.le)
  refine checkLowRun_sound len kStart _ _ _ ?_ ?_ hR_pb.1 hR_pb.2 hok
  · rw [List.map_map]; simp [Function.comp_def]
  · intro e he
    obtain ⟨r, hr_mem, rfl⟩ := List.mem_map.mp he
    have hprop := certRadAtoms_valid_props r hr_mem
    have htDR : (0 : ℝ) < (r.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
    exact powBounds_sound hS_pos (by omega) (by positivity)
      (by
        calc (((r.tNum * certScale) / r.tDen : Nat) : ℝ) / (certScale : ℝ)
            ≤ ((r.tNum * certScale : Nat) : ℝ) / (r.tDen : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
          _ = (r.tNum : ℝ) / (r.tDen : ℝ) := by push_cast; field_simp [hSR.ne', htDR.ne'])
      (by
        calc (r.tNum : ℝ) / (r.tDen : ℝ)
            = ((r.tNum * certScale : Nat) : ℝ) / (r.tDen : ℝ) / (certScale : ℝ) := by
                push_cast; field_simp [hSR.ne', htDR.ne']
          _ ≤ ((divCeil (r.tNum * certScale) r.tDen : Nat) : ℝ) / (certScale : ℝ) :=
              div_le_div_of_nonneg_right (real_div_le_divCeil _ hprop.1) hSR.le)

theorem low_degrees_valid {k : Nat} (hk : k < certKCut) :
    certC68a.tau k ≤ (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) + certC68a.nuHat k ∧
    (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) +
      certC68a.nuHat k ≤ certC68a.JLower k + certC68a.tau k := by
  have hk' : k < 1560 := by unfold certKCut at hk; exact hk
  by_cases h0 : k < 120
  · exact checkLowSlice_sound (by norm_num) low_slice_0 k (by omega) (by omega)
  · by_cases h1 : k < 240
    · exact checkLowSlice_sound (by norm_num) low_slice_1 k (by omega) (by omega)
    · by_cases h2 : k < 360
      · exact checkLowSlice_sound (by norm_num) low_slice_2 k (by omega) (by omega)
      · by_cases h3 : k < 480
        · exact checkLowSlice_sound (by norm_num) low_slice_3 k (by omega) (by omega)
        · by_cases h4 : k < 600
          · exact checkLowSlice_sound (by norm_num) low_slice_4 k (by omega) (by omega)
          · by_cases h5 : k < 720
            · exact checkLowSlice_sound (by norm_num) low_slice_5 k (by omega) (by omega)
            · by_cases h6 : k < 840
              · exact checkLowSlice_sound (by norm_num) low_slice_6 k (by omega) (by omega)
              · by_cases h7 : k < 960
                · exact checkLowSlice_sound (by norm_num) low_slice_7 k (by omega) (by omega)
                · by_cases h8 : k < 1080
                  · exact checkLowSlice_sound (by norm_num) low_slice_8 k (by omega) (by omega)
                  · by_cases h9 : k < 1200
                    · exact checkLowSlice_sound (by norm_num) low_slice_9 k (by omega) (by omega)
                    · by_cases h10 : k < 1320
                      · exact checkLowSlice_sound (by norm_num) low_slice_10 k (by omega) (by omega)
                      · by_cases h11 : k < 1440
                        · exact checkLowSlice_sound (by norm_num) low_slice_11 k (by omega) (by omega)
                        · exact checkLowSlice_sound (by norm_num) low_slice_12 k (by omega) (by omega)

end Korenblum68a
