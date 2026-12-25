module
/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.LowSoundness
public import Korenblum68a.Parseval
public import Korenblum68a.KernelIneq

/-!
# Soundness of Bernstein Blocks, Analytic Tails, and Final Theorem `C_68a ≥ 26377557 / 50000000`

Proves:
1. `bernA_all_valid` & `bernB_all_valid` + contiguity (`checkContiguous_sound`).
2. `bernBlockA_sound`: `A_k ≥ 0` for every integer `k ∈ [L, U]`.
3. `bernBlockB_sound`: `B_k ≥ 0` for every integer `k ∈ [L, U]`.
4. `tailA_sound`: `A_k ≥ 0` for every integer `k ≥ certKATail`.
5. `tailB_sound`: `B_k ≥ 0` for every integer `k ≥ certKBTail`.
6. `korenblum_admissible_26377557_div_50000000` and `korenblum_const_ge_26377557_div_50000000`.
-/

open scoped BigOperators
open MeasureTheory

@[expose] public section

namespace Korenblum68a

private lemma fin_sum_eq_list_map_sum' {α : Type*} (l : List α) (f : α → ℝ) :
    (∑ j : Fin l.length, f l[j]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun j : Fin (t.length + 1) => f (a :: t)[j])

private lemma foldl_add_eq {α : Type*} (l : List α) (f : α → Nat) (acc : Nat) :
    l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma phiInf_one' {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) : phiInf q 1 = 0 := by
  have ht := phiInf_tendsto_partial hq0 hq1 zero_le_one
  have hev : ∀ᶠ N in Filter.atTop, (∏ n ∈ Finset.range N, (1 - 1 * q ^ n) / (1 + 1 * q ^ n)) = 0 := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hN) (by simp)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

private lemma certRDen_pos' : 0 < certRDen := by unfold certRDen; norm_num
private lemma certQDen_pos' : 0 < certQDen := by unfold certQDen; norm_num
private lemma certRNum_pos' : 0 < certRNum := by unfold certRNum; norm_num
private lemma certRNum_lt_RDen' : certRNum < certRDen := by unfold certRNum certRDen; norm_num
private lemma certR_sub_Q_pos' : 0 < certRNum * certQDen - certQNum * certRDen := by
  unfold certRNum certRDen certQNum certQDen; norm_num
private lemma certGammaDen_pos' : 0 < certGammaDen := by unfold certGammaDen; norm_num

/-! ### 1. Combined Block Checks & Contiguity -/

lemma checkContiguous_sound :
    ∀ (cur kEnd : Nat) (bs : List (Nat × Nat)),
      checkContiguous cur kEnd bs = true →
      ∀ k : Nat, cur ≤ k → k ≤ kEnd → ∃ b ∈ bs, b.1 ≤ k ∧ k ≤ b.2 ∧ b.2 ≤ kEnd := by
  intro cur kEnd bs
  induction bs generalizing cur with
  | nil =>
    intro h k h1 h2
    unfold checkContiguous at h
    have := of_decide_eq_true h
    omega
  | cons b rest ih =>
    intro h k h1 h2
    unfold checkContiguous at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hbL, hbLU⟩, hrest⟩ := h
    have hbU_le : b.2 ≤ kEnd := by
      have hmono : ∀ (c ke : Nat) (ds : List (Nat × Nat)), checkContiguous c ke ds = true → c ≤ ke + 1 := by
        intro c ke ds; induction ds generalizing c with
        | nil => intro hh; unfold checkContiguous at hh; have := of_decide_eq_true hh; omega
        | cons d rr ihr =>
          intro hh; unfold checkContiguous at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
          have := ihr (d.2 + 1) hh.2; omega
      have := hmono (b.2 + 1) kEnd rest hrest; omega
    by_cases hk : k ≤ b.2
    · exact ⟨b, List.mem_cons_self, by omega, hk, hbU_le⟩
    · obtain ⟨b', hb'mem, hb'1, hb'2, hb'3⟩ := ih (b.2 + 1) hrest k (by omega) h2
      exact ⟨b', List.mem_cons_of_mem _ hb'mem, hb'1, hb'2, hb'3⟩

lemma bernA_all_valid : certBlocksA.all checkBernBlockA = true := by
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hlen : certBlocksA.length = 95 := by decide +kernel
  have check_chunk : ∀ (d k : Nat) (hk : ((certBlocksA.drop d).take k).all checkBernBlockA = true),
      d ≤ i → i < d + k → checkBernBlockA certBlocksA[i] = true := by
    intro d k hk h1 h2
    refine (List.all_eq_true.mp hk) certBlocksA[i] ?_
    rw [List.mem_iff_getElem]
    refine ⟨i - d, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  by_cases h0 : i < 19
  · exact check_chunk 0 19 (by simpa using bernA_valid_0) (by omega) (by omega)
  · by_cases h1 : i < 38
    · exact check_chunk 19 19 bernA_valid_1 (by omega) (by omega)
    · by_cases h2 : i < 57
      · exact check_chunk 38 19 bernA_valid_2 (by omega) (by omega)
      · by_cases h3 : i < 76
        · exact check_chunk 57 19 bernA_valid_3 (by omega) (by omega)
        · exact check_chunk 76 19 bernA_valid_4 (by omega) (by omega)

lemma bernB_all_valid : certBlocksB.all checkBernBlockB = true := by
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have hlen : certBlocksB.length = 68 := by decide +kernel
  have check_chunk : ∀ (d k : Nat) (hk : ((certBlocksB.drop d).take k).all checkBernBlockB = true),
      d ≤ i → i < d + k → checkBernBlockB certBlocksB[i] = true := by
    intro d k hk h1 h2
    refine (List.all_eq_true.mp hk) certBlocksB[i] ?_
    rw [List.mem_iff_getElem]
    refine ⟨i - d, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  by_cases h0 : i < 17
  · exact check_chunk 0 17 (by simpa using bernB_valid_0) (by omega) (by omega)
  · by_cases h1 : i < 34
    · exact check_chunk 17 17 bernB_valid_1 (by omega) (by omega)
    · by_cases h2 : i < 51
      · exact check_chunk 34 17 bernB_valid_2 (by omega) (by omega)
      · exact check_chunk 51 17 bernB_valid_3 (by omega) (by omega)

/-! ### 2. `listSetAdd` / `listGetInt` Polynomial Helpers -/

lemma listGetInt_listSetAdd (xs : List Int) (idx i : Nat) (val : Int) :
    listGetInt (listSetAdd xs idx val) i =
      listGetInt xs i + (if i = idx ∧ i < xs.length then val else 0) := by
  induction xs generalizing idx i with
  | nil => simp [listSetAdd, listGetInt]
  | cons x rest ih =>
    cases idx with
    | zero =>
      cases i with
      | zero => simp [listSetAdd, listGetInt]
      | succ i' => simp [listSetAdd, listGetInt]
    | succ idx' =>
      cases i with
      | zero => simp [listSetAdd, listGetInt]
      | succ i' =>
        simp only [listSetAdd, listGetInt, List.drop_succ_cons, List.length_cons] at ih ⊢
        simpa [Nat.succ_inj, Nat.succ_lt_succ_iff] using ih idx' i'

/-- Evaluate `∑_{m=0}^{d} (listGetInt xs m) * u ^ m`. -/
noncomputable def evalIntPoly (xs : List Int) (u : ℝ) : ℝ :=
  ∑ m ∈ Finset.range xs.length, (listGetInt xs m : ℝ) * u ^ m

lemma length_listSetAdd (xs : List Int) (idx : Nat) (val : Int) :
    (listSetAdd xs idx val).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [listSetAdd]
  | cons x rest ih =>
    cases idx <;> simp [listSetAdd, ih]

lemma evalIntPoly_listSetAdd (xs : List Int) {idx : Nat} (hidx : idx < xs.length) (val : Int) (u : ℝ) :
    evalIntPoly (listSetAdd xs idx val) u = evalIntPoly xs u + (val : ℝ) * u ^ idx := by
  unfold evalIntPoly
  rw [length_listSetAdd]
  have hpt : ∀ m ∈ Finset.range xs.length,
      (listGetInt (listSetAdd xs idx val) m : ℝ) * u ^ m =
        (listGetInt xs m : ℝ) * u ^ m + (if m = idx then (val : ℝ) * u ^ m else 0) := by
    intro m hm
    have hmlt : m < xs.length := Finset.mem_range.mp hm
    simp only [listGetInt_listSetAdd, hmlt, and_true]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hidx]

/-! ### 3. Bernstein Degree-6 & Degree-8 Positivity -/

lemma bernstein_pos_deg6 {p : List Int} (hlen : p.length = 7)
    (hpos : ∀ j ∈ Finset.range 7,
      0 < (bernRow6 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalIntPoly p u := by
  have h := poly_nonneg_of_bernstein_nonneg (d := 6) (a := fun m => (listGetInt p m : ℝ)) (by
    intro j hj
    have hj' : j ∈ Finset.range 7 := hj
    have hp := hpos j hj'
    have h0 : (0 : ℝ) ≤ ((((bernRow6 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int)) : Int) : ℝ) := by
      rw [← Int.cast_zero]; exact Int.cast_le.mpr hp.le
    have hscale : ((((bernRow6 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int)) : Int) : ℝ) *
        ((Nat.choose 6 j : ℝ) / 60) =
        ∑ m ∈ Finset.range (j + 1), (listGetInt p m : ℝ) * ((6 - m).choose (j - m) : ℝ) := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
        have := Finset.mem_range.mp hj'; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [bernRow6, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, Int.ofNat_eq_natCast];
          push_cast; norm_num [Nat.choose]; ring)
    rw [← hscale]
    exact mul_nonneg h0 (by positivity)) hu0 hu1
  unfold evalIntPoly; rw [hlen]; exact h

lemma bernstein_pos_deg8 {p : List Int} (hlen : p.length = 9)
    (hpos : ∀ j ∈ Finset.range 9,
      0 < (bernRow8 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ evalIntPoly p u := by
  have h := poly_nonneg_of_bernstein_nonneg (d := 8) (a := fun m => (listGetInt p m : ℝ)) (by
    intro j hj
    have hj' : j ∈ Finset.range 9 := hj
    have hp := hpos j hj'
    have h0 : (0 : ℝ) ≤ ((((bernRow8 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int)) : Int) : ℝ) := by
      rw [← Int.cast_zero]; exact Int.cast_le.mpr hp.le
    have hscale : ((((bernRow8 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int)) : Int) : ℝ) *
        ((Nat.choose 8 j : ℝ) / 280) =
        ∑ m ∈ Finset.range (j + 1), (listGetInt p m : ℝ) * ((8 - m).choose (j - m) : ℝ) := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
        have := Finset.mem_range.mp hj'; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [bernRow8, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, Int.ofNat_eq_natCast];
          push_cast; norm_num [Nat.choose]; ring)
    rw [← hscale]
    exact mul_nonneg h0 (by positivity)) hu0 hu1
  unfold evalIntPoly; rw [hlen]; exact h

/-! ### 4. Analytic Tails `Tail A` (`k ≥ 3286975`) and `Tail B` (`k ≥ 2230322`) -/

lemma tailA_sound {k : Nat} (hk : certKATail ≤ k) :
    certC68a.tau k ≤
      (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) + certC68a.nuHat k := by
  have hok := certTailA_valid
  unfold checkTailA at hok
  cases hlast : certRadAtoms.getLast? with
  | none => simp [hlast] at hok
  | some rR =>
    simp only [hlast, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨htR_eq, htail_ineq⟩ := hok
    have hmem : rR ∈ certRadAtoms := List.mem_of_getLast? hlast
    obtain ⟨idx, hidx, hrR_eq⟩ := List.getElem_of_mem hmem
    have hprop := certRadAtoms_valid_props rR hmem
    have htDR : (0 : ℝ) < (rR.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
    have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos'
    have htR_R : (rR.tNum : ℝ) / (rR.tDen : ℝ) = certR := by
      unfold certR; rw [div_eq_div_iff htDR.ne' hRDR.ne']; exact_mod_cast htR_eq
    have hwR_ge : certR ≤ ((rR.W : ℝ) / (certWScale : ℝ)) * ((k : ℝ) + 1) := by
      have h1 : certR ≤ ((rR.W : ℝ) / (certWScale : ℝ)) * ((certKATail : ℝ) + 1) := by
        unfold certR
        rw [div_le_iff₀ hRDR, show ((rR.W : ℝ) / (certWScale : ℝ)) * ((certKATail : ℝ) + 1) * (certRDen : ℝ) =
          ((rR.W * (certKATail + 1) * certRDen : Nat) : ℝ) / (certWScale : ℝ) by push_cast; ring,
          le_div_iff₀ (Nat.cast_pos.mpr certWScale_pos)]
        exact_mod_cast htail_ineq
      have hk_le : (certKATail : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      exact h1.trans (mul_le_mul_of_nonneg_left hk_le (by positivity))
    have hterm : certC68a.tau k ≤ certC68a.wRad ⟨idx, hidx⟩ * (certC68a.tRad ⟨idx, hidx⟩) ^ k := by
      unfold HybridCert.tau
      change certR ^ (k + 1) / ((k : ℝ) + 1) ≤
        ((certRadAtoms[idx].W : ℝ) / (certWScale : ℝ)) * ((certRadAtoms[idx].tNum : ℝ) / (certRadAtoms[idx].tDen : ℝ)) ^ k
      rw [hrR_eq, htR_R, pow_succ', div_le_iff₀ (by positivity)]
      have hR0 : 0 ≤ certR ^ k := pow_nonneg (certQ_pos.le.trans certGlobalGeom_sound.2.2.1.le) k
      calc certR * certR ^ k ≤ (((rR.W : ℝ) / (certWScale : ℝ)) * ((k : ℝ) + 1)) * certR ^ k :=
            mul_le_mul_of_nonneg_right hwR_ge hR0
        _ = _ := by ring
    have hsum_ge : certC68a.wRad ⟨idx, hidx⟩ * (certC68a.tRad ⟨idx, hidx⟩) ^ k ≤
        ∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k :=
      Finset.single_le_sum (fun i _ => mul_nonneg (certC68a.hwRad i)
        (pow_nonneg (certQ_pos.le.trans (certC68a.htRad i).1) k)) (Finset.mem_univ _)
    linarith [certC68a.nuHat_nonneg k]

private lemma tailB_kw_dec {ka : KernAtom} (hka_mem : ka ∈ certKernAtoms)
    {n : Nat} (hn : certKBTail ≤ n) :
    kernelWeight certQ (kernAtomS ka) n ≤ kernelWeight certQ (kernAtomS ka) certKBTail * certR ^ (n - certKBTail) := by
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos'
  have hcDR : (0 : ℝ) < (certKernCDen : ℝ) := Nat.cast_pos.mpr certKernCDen_pos
  have hv := certKernAtom_valid hka_mem
  have hq_step : certQ ^ (certKBTail + 1) * (1 - certR) < kernAtomS ka * (certR - certQ) := by
    have hq_lt_half : certQ < 1 / 2 := by rw [certQ_eq]; unfold certQNum certQDen; norm_num
    have hq_gt_quarter : (1 : ℝ) / 4 < certQ := by rw [certQ_eq]; unfold certQNum certQDen; norm_num
    have hR_gt_34 : (3 : ℝ) / 4 < certR := by unfold certR certRNum certRDen; norm_num
    have hR_lt1 : certR < 1 := certGlobalGeom_sound.2.2.2.1
    have hc_gt_q : certQ < (ka.cNum : ℝ) / (certKernCDen : ℝ) := by
      rw [certQ_eq, div_lt_div_iff₀ hqDR hcDR]; exact_mod_cast hv.2.2
    have hm_le_tail : ka.m + 10 ≤ certKBTail + 1 := by
      have := certNuCutHi_valid; unfold checkNuCutHi at this
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have h1 : ka.m ≤ certMMax := hv.1
      have h2 : certMMax < certKCut := this.1
      unfold certKBTail certKCut at *; omega
    have hq_pow_small : certQ ^ (certKBTail + 1 - ka.m) < (1 : ℝ) / 16 := by
      calc certQ ^ (certKBTail + 1 - ka.m)
          ≤ certQ ^ 10 := pow_le_pow_of_le_one certQ_pos.le certQ_lt_one.le (by omega)
        _ ≤ ((1 : ℝ) / 2) ^ 10 := pow_le_pow_left₀ certQ_pos.le hq_lt_half.le 10
        _ < 1 / 16 := by norm_num
    have hpow : certQ ^ (certKBTail + 1) = certQ ^ (certKBTail + 1 - ka.m) * certQ ^ ka.m := by
      rw [← pow_add]; exact congrArg (certQ ^ ·) (by omega)
    have hqm_pos : 0 < certQ ^ ka.m := pow_pos certQ_pos ka.m
    have h1 : certQ ^ (certKBTail + 1 - ka.m) * (1 - certR) <
        ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * (certR - certQ) := by
      calc certQ ^ (certKBTail + 1 - ka.m) * (1 - certR)
          < ((1 : ℝ) / 16) * ((1 : ℝ) / 4) :=
            mul_lt_mul'' hq_pow_small (by linarith) (pow_nonneg certQ_pos.le _) (by linarith)
        _ < ((1 : ℝ) / 4) * ((1 : ℝ) / 4) := by norm_num
        _ < ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * (certR - certQ) :=
            mul_lt_mul'' (hq_gt_quarter.trans hc_gt_q) (by linarith) (by norm_num) (by norm_num)
    calc certQ ^ (certKBTail + 1) * (1 - certR)
        = certQ ^ (certKBTail + 1 - ka.m) * (1 - certR) * certQ ^ ka.m := by rw [hpow]; ring
      _ < ((ka.cNum : ℝ) / (certKernCDen : ℝ)) * (certR - certQ) * certQ ^ ka.m :=
          mul_lt_mul_of_pos_right h1 hqm_pos
      _ = kernAtomS ka * (certR - certQ) := by unfold kernAtomS; ring
  induction n with
  | zero => exfalso; unfold certKBTail at hn; omega
  | succ n' ih =>
    by_cases hle : certKBTail ≤ n'
    · have hqn : certQ ^ (n' + 1) ≤ certQ ^ (certKBTail + 1) :=
        pow_le_pow_of_le_one certQ_pos.le certQ_lt_one.le (by omega)
      have hstep : kernelWeight certQ (kernAtomS ka) (n' + 1) ≤
          certR * kernelWeight certQ (kernAtomS ka) n' := by
        unfold kernelWeight
        have hs0 : 0 < kernAtomS ka := kernAtomS_pos hka_mem
        rw [show certR * ((1 + kernAtomS ka) * certQ ^ n' / (certQ ^ n' + kernAtomS ka)) =
          certR * (1 + kernAtomS ka) * certQ ^ n' / (certQ ^ n' + kernAtomS ka) by ring]
        rw [div_le_div_iff₀ (add_pos (pow_pos certQ_pos _) hs0) (add_pos (pow_pos certQ_pos _) hs0)]
        have hR_lt1 : certR < 1 := certGlobalGeom_sound.2.2.2.1
        have hq_ineq : certQ ^ (n' + 1) * (1 - certR) ≤ kernAtomS ka * (certR - certQ) :=
          (mul_le_mul_of_nonneg_right hqn (by linarith)).trans hq_step.le
        have hfactor : (certR * (1 + kernAtomS ka) * certQ ^ n') * (certQ ^ (n' + 1) + kernAtomS ka) -
            ((1 + kernAtomS ka) * certQ ^ (n' + 1)) * (certQ ^ n' + kernAtomS ka) =
            (1 + kernAtomS ka) * certQ ^ n' * (kernAtomS ka * (certR - certQ) - certQ ^ (n' + 1) * (1 - certR)) := by
          rw [pow_succ]; ring
        have hnn : 0 ≤ (1 + kernAtomS ka) * certQ ^ n' *
            (kernAtomS ka * (certR - certQ) - certQ ^ (n' + 1) * (1 - certR)) :=
          mul_nonneg (mul_nonneg (by linarith) (pow_nonneg certQ_pos.le _)) (by linarith)
        linarith
      calc kernelWeight certQ (kernAtomS ka) (n' + 1)
          ≤ certR * kernelWeight certQ (kernAtomS ka) n' := hstep
        _ ≤ certR * (kernelWeight certQ (kernAtomS ka) certKBTail * certR ^ (n' - certKBTail)) :=
            mul_le_mul_of_nonneg_left (ih hle) hR0.le
        _ = kernelWeight certQ (kernAtomS ka) certKBTail * certR ^ (n' + 1 - certKBTail) := by
            rw [show n' + 1 - certKBTail = (n' - certKBTail) + 1 by omega, pow_succ]; ring
    · have heq : n' + 1 = certKBTail := by omega
      rw [heq]; simp

private lemma tailB_ratio_decay {m : Nat} (hm : certKBTail ≤ m) :
    (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ m) + certC68a.nuHat m ≤
      ((∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ certKBTail) +
        certC68a.nuHat certKBTail) * certR ^ (m - certKBTail) := by
  have hrad_le : (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ m) ≤
      (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ certKBTail) * certR ^ (m - certKBTail) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have ht_le : (certC68a.tRad i) ^ (m - certKBTail) ≤ certR ^ (m - certKBTail) :=
      pow_le_pow_left₀ (certQ_pos.le.trans (certC68a.htRad i).1) (certC68a.htRad i).2 _
    have hpow : (certC68a.tRad i) ^ m = (certC68a.tRad i) ^ certKBTail * (certC68a.tRad i) ^ (m - certKBTail) := by
      rw [← pow_add]; exact congrArg ((certC68a.tRad i) ^ ·) (by omega)
    rw [hpow]
    calc certC68a.wRad i * ((certC68a.tRad i) ^ certKBTail * (certC68a.tRad i) ^ (m - certKBTail))
        = certC68a.wRad i * (certC68a.tRad i) ^ certKBTail * (certC68a.tRad i) ^ (m - certKBTail) := by ring
      _ ≤ certC68a.wRad i * (certC68a.tRad i) ^ certKBTail * certR ^ (m - certKBTail) :=
          mul_le_mul_of_nonneg_left ht_le (mul_nonneg (certC68a.hwRad i)
            (pow_nonneg (certQ_pos.le.trans (certC68a.htRad i).1) _))
  have hnu_le : certC68a.nuHat m ≤ certC68a.nuHat certKBTail * certR ^ (m - certKBTail) := by
    unfold HybridCert.nuHat
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdec := tailB_kw_dec (List.getElem_mem i.isLt) hm
    calc certC68a.vKern i * kernelWeight (certC68a.c ^ 2) (certC68a.sKern i) m
        ≤ certC68a.vKern i * (kernelWeight (certC68a.c ^ 2) (certC68a.sKern i) certKBTail * certR ^ (m - certKBTail)) :=
          mul_le_mul_of_nonneg_left hdec (certC68a.hvKern i)
      _ = certC68a.vKern i * kernelWeight (certC68a.c ^ 2) (certC68a.sKern i) certKBTail * certR ^ (m - certKBTail) := by ring
  exact (add_le_add hrad_le hnu_le).trans_eq (by ring)

private lemma tailB_JL_lb {r1 r2 : ℝ} (hR_r1 : certR < r1) (hr1_r2 : r1 < r2) (hr2_1 : r2 < 1) (k : Nat) :
    certC68a.γR * (1 - r2) * (r2 - r1) * r1 ^ k ≤ certC68a.JLower k := by
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  have hr10 : 0 < r1 := hR0.trans hR_r1
  have hr20 : 0 < r2 := hr10.trans hr1_r2
  have hJL_int : certC68a.JLower k = certC68a.γR * ∫ t in certR..1, (1 - t) * t ^ k := by
    rw [certC68a.JLower_eq k, integral_one_sub_mul_pow]; simp only [one_pow]; congr 1
  rw [hJL_int]
  have hc : Continuous (fun t : ℝ => (1 - t) * t ^ k) := (continuous_const.sub continuous_id).mul (continuous_pow k)
  have hsub1 : (∫ t in r1..r2, (1 - t) * t ^ k) ≤ ∫ t in certR..1, (1 - t) * t ^ k := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable certR r1) (hc.intervalIntegrable r1 r2)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable certR r2) (hc.intervalIntegrable r2 1)
    have hnn1 : 0 ≤ ∫ t in certR..r1, (1 - t) * t ^ k :=
      intervalIntegral.integral_nonneg hR_r1.le fun t ht =>
        mul_nonneg (by linarith [ht.2, hr1_r2, hr2_1]) (pow_nonneg (hR0.le.trans ht.1) k)
    have hnn2 : 0 ≤ ∫ t in r2..1, (1 - t) * t ^ k :=
      intervalIntegral.integral_nonneg hr2_1.le fun t ht =>
        mul_nonneg (by linarith [ht.2]) (pow_nonneg (hr20.le.trans ht.1) k)
    linarith
  have hsub2 : (1 - r2) * (r2 - r1) * r1 ^ k ≤ ∫ t in r1..r2, (1 - t) * t ^ k := by
    have hconst : (1 - r2) * r1 ^ k * (r2 - r1) = ∫ _t in r1..r2, (1 - r2) * r1 ^ k := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [show (1 - r2) * (r2 - r1) * r1 ^ k = (1 - r2) * r1 ^ k * (r2 - r1) by ring, hconst]
    exact intervalIntegral.integral_mono_on hr1_r2.le intervalIntegrable_const (hc.intervalIntegrable r1 r2)
      fun t ht => mul_le_mul (by linarith [ht.2]) (pow_le_pow_left₀ hr10.le ht.1 k)
        (pow_nonneg hr10.le k) (by linarith [ht.2, hr2_1])
  linarith [mul_le_mul_of_nonneg_left (hsub2.trans hsub1) certC68a.hγR]

private lemma tailB_beta_le1 (i : Fin certC68a.nRad) : betaTheta certC (certC68a.tRad i) ≤ 1 := by
  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos'
  have hprop := certRadAtoms_valid_props certRadAtoms[i] (List.getElem_mem i.isLt)
  by_cases hqeq : certRadAtoms[i].tNum * certQDen = certQNum * certRadAtoms[i].tDen
  · have : certC68a.tRad i = certC ^ 2 := by
      have htDR : (0 : ℝ) < (certRadAtoms[i].tDen : ℝ) := Nat.cast_pos.mpr hprop.1
      change (certRadAtoms[i].tNum : ℝ) / (certRadAtoms[i].tDen : ℝ) = certC ^ 2
      rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq]
      rw [div_eq_div_iff htDR.ne' hqDR.ne']; exact_mod_cast hqeq
    rw [this]; unfold betaTheta sigmaTheta
    have hc0 : 0 < certC := certGlobalGeom_sound.1
    rw [div_self (pow_ne_zero 2 hc0.ne'), show certC ^ 2 = certQ from rfl, phiInf_one' certQ_pos.le certQ_lt_one]
    norm_num
  · have ht_gt : certC ^ 2 < certC68a.tRad i :=
      lt_of_le_of_ne (certC68a.htRad i).1 fun heq => hqeq (by
        have htDR : (0 : ℝ) < (certRadAtoms[i].tDen : ℝ) := Nat.cast_pos.mpr hprop.1
        change certC ^ 2 = (certRadAtoms[i].tNum : ℝ) / (certRadAtoms[i].tDen : ℝ) at heq
        rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq] at heq
        exact_mod_cast ((div_eq_div_iff hqDR.ne' htDR.ne').mp heq).symm)
    have hσ := sigmaTheta_pos certGlobalGeom_sound.1 certGlobalGeom_sound.2.1 ht_gt
      (lt_of_le_of_lt (certC68a.htRad i).2 certGlobalGeom_sound.2.2.2.1)
    have hσ0 : 0 ≤ sigmaTheta certC (certC68a.tRad i) := hσ.le
    unfold betaTheta
    rw [div_le_one (by linarith : 0 < 1 + sigmaTheta certC (certC68a.tRad i))]
    linarith

private lemma tailB_nu_ub (hcut_le : certKCut ≤ certKBTail) :
    certC68a.nuHat certKBTail ≤
      ((certNuCutHi : ℝ) / ((certVScale * certScale : Nat) : ℝ)) *
        (((powBounds certScale ((certQNum * certScale) / certQDen)
          (divCeil (certQNum * certScale) certQDen) (certKBTail - certKCut)).2 : ℝ) / (certScale : ℝ)) := by
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos'
  have hqLo : (((certQNum * certScale) / certQDen : Nat) : ℝ) / (certScale : ℝ) ≤ certQ := by
    rw [certQ_eq]
    calc (((certQNum * certScale) / certQDen : Nat) : ℝ) / (certScale : ℝ)
        ≤ ((certQNum * certScale : Nat) : ℝ) / (certQDen : ℝ) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
      _ = (certQNum : ℝ) / (certQDen : ℝ) := by push_cast; field_simp [hSR.ne', hqDR.ne']
  have hqHi : certQ ≤ ((divCeil (certQNum * certScale) certQDen : Nat) : ℝ) / (certScale : ℝ) := by
    rw [certQ_eq]
    calc (certQNum : ℝ) / (certQDen : ℝ)
        = ((certQNum * certScale : Nat) : ℝ) / (certQDen : ℝ) / (certScale : ℝ) := by
            push_cast; field_simp [hSR.ne', hqDR.ne']
      _ ≤ ((divCeil (certQNum * certScale) certQDen : Nat) : ℝ) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ (by exact_mod_cast hqDR)) hSR.le
  have hqDiff := (powBounds_sound (n := certKBTail - certKCut) certScale_pos
    (by unfold certKBTail certKCut; norm_num) certQ_pos.le hqLo hqHi).2
  exact (certNuCutHi_sound hcut_le).trans (mul_le_mul_of_nonneg_left hqDiff (by positivity))

private lemma tailB_r1k_lo :
    (((powBounds certScale ((certTailBR1Num * certScale) / certTailBR1Den)
      (divCeil (certTailBR1Num * certScale) certTailBR1Den) certKBTail).1 : ℝ) / (certScale : ℝ)) ≤
      ((certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) ^ certKBTail := by
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hr1DR : (0 : ℝ) < (certTailBR1Den : ℝ) := Nat.cast_pos.mpr (by unfold certTailBR1Den; norm_num)
  have hr10 : (0 : ℝ) ≤ (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) := by positivity
  have hr1Lo : (((certTailBR1Num * certScale) / certTailBR1Den : Nat) : ℝ) / (certScale : ℝ) ≤
      (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) :=
    (div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le).trans_eq
      (by push_cast; field_simp [hSR.ne', hr1DR.ne'])
  have hr1Hi : (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) ≤
      ((divCeil (certTailBR1Num * certScale) certTailBR1Den : Nat) : ℝ) / (certScale : ℝ) :=
    (show (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) =
      ((certTailBR1Num * certScale : Nat) : ℝ) / (certTailBR1Den : ℝ) / (certScale : ℝ) by
        push_cast; field_simp [hSR.ne', hr1DR.ne']).le.trans
      (div_le_div_of_nonneg_right (real_div_le_divCeil _ (by exact_mod_cast hr1DR)) hSR.le)
  exact (powBounds_sound (n := certKBTail) certScale_pos (by unfold certKBTail; norm_num) hr10 hr1Lo hr1Hi).1

private lemma tailB_rad_term_ub (r : RadAtom) (hr_mem : r ∈ certRadAtoms) :
    ((r.W : ℝ) / (certWScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ certKBTail ≤
      ((r.W * (powBounds certScale ((r.tNum * certScale) / r.tDen)
        (divCeil (r.tNum * certScale) r.tDen) certKBTail).2 : Nat) : ℝ) / ((certWScale * certScale : Nat) : ℝ) := by
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hWSR : (0 : ℝ) < (certWScale : ℝ) := Nat.cast_pos.mpr certWScale_pos
  have hprop := certRadAtoms_valid_props r hr_mem
  have htDR : (0 : ℝ) < (r.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
  have hlo : (((r.tNum * certScale) / r.tDen : Nat) : ℝ) / (certScale : ℝ) ≤ (r.tNum : ℝ) / (r.tDen : ℝ) := by
    calc (((r.tNum * certScale) / r.tDen : Nat) : ℝ) / (certScale : ℝ)
        ≤ ((r.tNum * certScale : Nat) : ℝ) / (r.tDen : ℝ) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
      _ = (r.tNum : ℝ) / (r.tDen : ℝ) := by push_cast; field_simp [hSR.ne', htDR.ne']
  have hhi : (r.tNum : ℝ) / (r.tDen : ℝ) ≤ ((divCeil (r.tNum * certScale) r.tDen : Nat) : ℝ) / (certScale : ℝ) := by
    calc (r.tNum : ℝ) / (r.tDen : ℝ)
        = ((r.tNum * certScale : Nat) : ℝ) / (r.tDen : ℝ) / (certScale : ℝ) := by
            push_cast; field_simp [hSR.ne', htDR.ne']
      _ ≤ ((divCeil (r.tNum * certScale) r.tDen : Nat) : ℝ) / (certScale : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ hprop.1) hSR.le
  have htk := (powBounds_sound (n := certKBTail) certScale_pos (by unfold certKBTail; norm_num)
    (div_nonneg (Nat.cast_nonneg _) htDR.le) hlo hhi).2
  have hterm_eq : ((r.W * (powBounds certScale ((r.tNum * certScale) / r.tDen)
        (divCeil (r.tNum * certScale) r.tDen) certKBTail).2 : Nat) : ℝ) / ((certWScale * certScale : Nat) : ℝ) =
      ((r.W : ℝ) / (certWScale : ℝ)) *
        (((powBounds certScale ((r.tNum * certScale) / r.tDen)
          (divCeil (r.tNum * certScale) r.tDen) certKBTail).2 : ℝ) / (certScale : ℝ)) := by
    push_cast; ring
  rw [hterm_eq]
  exact mul_le_mul_of_nonneg_left htk (div_nonneg (Nat.cast_nonneg _) hWSR.le)

private lemma tailB_rad_list_le (rs : List RadAtom) (f : RadAtom → ℝ) (g : RadAtom → Nat)
    (S : Nat) (h : ∀ r ∈ rs, f r ≤ (g r : ℝ) / (S : ℝ)) :
    (rs.map f).sum ≤ ((rs.map g).sum : ℝ) / (S : ℝ) := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    exact add_le_add (h r List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma tailB_rad_ub :
    (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ certKBTail) ≤
      ((certRadAtoms.foldl (fun acc r =>
        let (_, tkHi) := powBounds certScale ((r.tNum * certScale) / r.tDen)
          (divCeil (r.tNum * certScale) r.tDen) certKBTail
        acc + r.W * tkHi) 0 : Nat) : ℝ) / ((certWScale * certScale : Nat) : ℝ) := by
  have hfold_eq : certRadAtoms.foldl (fun acc r =>
      let (_, tkHi) := powBounds certScale ((r.tNum * certScale) / r.tDen)
        (divCeil (r.tNum * certScale) r.tDen) certKBTail
      acc + r.W * tkHi) 0 =
    (certRadAtoms.map fun r => r.W * (powBounds certScale ((r.tNum * certScale) / r.tDen)
      (divCeil (r.tNum * certScale) r.tDen) certKBTail).2).sum := by
    simpa only [zero_add] using foldl_add_eq certRadAtoms
      (fun r => r.W * (powBounds certScale ((r.tNum * certScale) / r.tDen)
        (divCeil (r.tNum * certScale) r.tDen) certKBTail).2) 0
  rw [hfold_eq]
  have heq : (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ certKBTail) =
      (certRadAtoms.map fun r => ((r.W : ℝ) / (certWScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ certKBTail).sum :=
    fin_sum_eq_list_map_sum' certRadAtoms (fun r => ((r.W : ℝ) / (certWScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ certKBTail)
  rw [heq]
  exact tailB_rad_list_le certRadAtoms
    (fun r => ((r.W : ℝ) / (certWScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ certKBTail)
    (fun r => r.W * (powBounds certScale ((r.tNum * certScale) / r.tDen)
      (divCeil (r.tNum * certScale) r.tDen) certKBTail).2)
    (certWScale * certScale)
    (fun r hr => tailB_rad_term_ub r hr)

private lemma tailB_arith (qDiffHi r1kLo radSumHi : Nat)
    (hr1_lt_r2 : certTailBR1Num * certTailBR2Den < certTailBR2Num * certTailBR1Den)
    (hr2_lt_1 : certTailBR2Num < certTailBR2Den)
    (hmain_ok :
      certGammaDen * certTailBR2Den * certTailBR2Den * certTailBR1Den *
          (certNuCutHi * qDiffHi + radSumHi * certVRatio * certScale) ≤
        certGammaNum * (certTailBR2Den - certTailBR2Num) *
          (certTailBR2Num * certTailBR1Den - certTailBR1Num * certTailBR2Den) *
          r1kLo * certVScale * certScale) :
    ((certNuCutHi : ℝ) * (qDiffHi : ℝ) + (radSumHi : ℝ) * (certVRatio : ℝ) * (certScale : ℝ)) /
        ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) ≤
      ((certGammaNum : ℝ) / (certGammaDen : ℝ)) * (1 - (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ)) *
        ((certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) - (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) *
        ((r1kLo : ℝ) / (certScale : ℝ)) := by
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hVR : (0 : ℝ) < (certVScale : ℝ) := Nat.cast_pos.mpr certVScale_pos
  have hgDR : (0 : ℝ) < (certGammaDen : ℝ) := Nat.cast_pos.mpr certGammaDen_pos'
  have hr1DR : (0 : ℝ) < (certTailBR1Den : ℝ) := Nat.cast_pos.mpr (by unfold certTailBR1Den; norm_num)
  have hr2DR : (0 : ℝ) < (certTailBR2Den : ℝ) := Nat.cast_pos.mpr (by unfold certTailBR2Den; norm_num)
  have hmain_R : ((certGammaDen * certTailBR2Den * certTailBR2Den * certTailBR1Den *
      (certNuCutHi * qDiffHi + radSumHi * certVRatio * certScale) : Nat) : ℝ) ≤
      ((certGammaNum * (certTailBR2Den - certTailBR2Num) *
        (certTailBR2Num * certTailBR1Den - certTailBR1Num * certTailBR2Den) *
        r1kLo * certVScale * certScale : Nat) : ℝ) := by exact_mod_cast hmain_ok
  have hsub2 : ((certTailBR2Den - certTailBR2Num : Nat) : ℝ) = (certTailBR2Den : ℝ) - (certTailBR2Num : ℝ) :=
    Nat.cast_sub hr2_lt_1.le
  have hsub12 : ((certTailBR2Num * certTailBR1Den - certTailBR1Num * certTailBR2Den : Nat) : ℝ) =
      (certTailBR2Num : ℝ) * (certTailBR1Den : ℝ) - (certTailBR1Num : ℝ) * (certTailBR2Den : ℝ) := by
    rw [Nat.cast_sub hr1_lt_r2.le]; push_cast; rfl
  rw [show (1 - (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ)) =
        ((certTailBR2Den : ℝ) - (certTailBR2Num : ℝ)) / (certTailBR2Den : ℝ) by field_simp [hr2DR.ne'],
    show (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) - (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) =
        ((certTailBR2Num : ℝ) * (certTailBR1Den : ℝ) - (certTailBR1Num : ℝ) * (certTailBR2Den : ℝ)) /
          ((certTailBR2Den : ℝ) * (certTailBR1Den : ℝ)) by field_simp [hr2DR.ne', hr1DR.ne']]
  rw [div_le_iff₀ (by positivity)]
  have hmul_eq : ((certGammaNum : ℝ) / (certGammaDen : ℝ)) *
        (((certTailBR2Den : ℝ) - (certTailBR2Num : ℝ)) / (certTailBR2Den : ℝ)) *
        (((certTailBR2Num : ℝ) * (certTailBR1Den : ℝ) - (certTailBR1Num : ℝ) * (certTailBR2Den : ℝ)) /
          ((certTailBR2Den : ℝ) * (certTailBR1Den : ℝ))) *
        ((r1kLo : ℝ) / (certScale : ℝ)) *
        ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) =
      (((certGammaNum * (certTailBR2Den - certTailBR2Num) *
        (certTailBR2Num * certTailBR1Den - certTailBR1Num * certTailBR2Den) *
        r1kLo * certVScale * certScale : Nat) : ℝ)) /
        ((certGammaDen : ℝ) * (certTailBR2Den : ℝ) * (certTailBR2Den : ℝ) * (certTailBR1Den : ℝ)) := by
    push_cast; rw [hsub2, hsub12]; field_simp [hgDR.ne', hr2DR.ne', hr1DR.ne', hSR.ne']
  rw [hmul_eq, le_div_iff₀ (by positivity)]
  push_cast [Nat.cast_sub hr2_lt_1.le, Nat.cast_sub hr1_lt_r2.le] at hmain_R ⊢
  linarith

private lemma tailB_sum_tail_le
    (hcut_le : certKCut ≤ certKBTail)
    (hR_lt_r1 : certRNum * certTailBR1Den < certTailBR1Num * certRDen)
    (hr1_lt_r2 : certTailBR1Num * certTailBR2Den < certTailBR2Num * certTailBR1Den)
    (hr2_lt_1 : certTailBR2Num < certTailBR2Den)
    (hmain_ok :
      let qLo := (certQNum * certScale) / certQDen
      let qHi := divCeil (certQNum * certScale) certQDen
      let r1Lo := (certTailBR1Num * certScale) / certTailBR1Den
      let r1Hi := divCeil (certTailBR1Num * certScale) certTailBR1Den
      let qDiffHi := (powBounds certScale qLo qHi (certKBTail - certKCut)).2
      let r1kLo := (powBounds certScale r1Lo r1Hi certKBTail).1
      let radSumHi := certRadAtoms.foldl (fun acc r =>
        let (_, tkHi) := powBounds certScale ((r.tNum * certScale) / r.tDen)
          (divCeil (r.tNum * certScale) r.tDen) certKBTail
        acc + r.W * tkHi) 0
      certGammaDen * certTailBR2Den * certTailBR2Den * certTailBR1Den *
          (certNuCutHi * qDiffHi + radSumHi * certVRatio * certScale) ≤
        certGammaNum * (certTailBR2Den - certTailBR2Num) *
          (certTailBR2Num * certTailBR1Den - certTailBR1Num * certTailBR2Den) *
          r1kLo * certVScale * certScale) :
    (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ certKBTail) +
        certC68a.nuHat certKBTail ≤
      certC68a.γR * (1 - (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ)) *
        ((certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) - (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) *
        ((certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) ^ certKBTail := by
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hVR : (0 : ℝ) < (certVScale : ℝ) := Nat.cast_pos.mpr certVScale_pos
  have hWSR : (0 : ℝ) < (certWScale : ℝ) := Nat.cast_pos.mpr certWScale_pos
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos'
  have hr1DR : (0 : ℝ) < (certTailBR1Den : ℝ) := Nat.cast_pos.mpr (by unfold certTailBR1Den; norm_num)
  have hr2DR : (0 : ℝ) < (certTailBR2Den : ℝ) := Nat.cast_pos.mpr (by unfold certTailBR2Den; norm_num)
  have hR_r1 : certR < (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) := by
    unfold certR; rw [div_lt_div_iff₀ hRDR hr1DR]; exact_mod_cast hR_lt_r1
  have hr1_r2 : (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) < (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) := by
    rw [div_lt_div_iff₀ hr1DR hr2DR]; exact_mod_cast hr1_lt_r2
  have hr2_1 : (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) < 1 := (div_lt_one hr2DR).mpr (Nat.cast_lt.mpr hr2_lt_1)
  have hcomb_ub : (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ certKBTail) +
        certC68a.nuHat certKBTail ≤
      ((certNuCutHi : ℝ) * (((powBounds certScale ((certQNum * certScale) / certQDen)
          (divCeil (certQNum * certScale) certQDen) (certKBTail - certKCut)).2 : Nat) : ℝ) +
        ((certRadAtoms.foldl (fun acc r =>
          let (_, tkHi) := powBounds certScale ((r.tNum * certScale) / r.tDen)
            (divCeil (r.tNum * certScale) r.tDen) certKBTail
          acc + r.W * tkHi) 0 : Nat) : ℝ) * (certVRatio : ℝ) * (certScale : ℝ)) /
        ((certVScale : ℝ) * (certScale : ℝ) * (certScale : ℝ)) := by
    refine (add_le_add tailB_rad_ub (tailB_nu_ub hcut_le)).trans_eq ?_
    rw [certVRatio_eq]; push_cast; field_simp [hVR.ne', hWSR.ne', hSR.ne']; ring
  have hmid := tailB_arith _ _ _ hr1_lt_r2 hr2_lt_1 hmain_ok
  have hlow_lb : certC68a.γR * (1 - (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ)) *
        ((certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) - (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) *
        (((powBounds certScale ((certTailBR1Num * certScale) / certTailBR1Den)
          (divCeil (certTailBR1Num * certScale) certTailBR1Den) certKBTail).1 : ℝ) / (certScale : ℝ)) ≤
      certC68a.γR * (1 - (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ)) *
        ((certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) - (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) *
        ((certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) ^ certKBTail :=
    mul_le_mul_of_nonneg_left tailB_r1k_lo
      (mul_nonneg (mul_nonneg certC68a.hγR (sub_nonneg.mpr hr2_1.le)) (sub_nonneg.mpr hr1_r2.le))
  exact (hcomb_ub.trans hmid).trans hlow_lb

lemma tailB_sound {k : Nat} (hk : certKBTail ≤ k) :
    (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) +
      certC68a.nuHat k ≤ certC68a.JLower k + certC68a.tau k := by
  have hok := certTailB_valid
  unfold checkTailB at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hR_lt_r1, hr1_lt_r2⟩, hr2_lt_1⟩, hcut_le⟩, _⟩, hmain_ok⟩ := hok
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos'
  have hr1DR : (0 : ℝ) < (certTailBR1Den : ℝ) := Nat.cast_pos.mpr (by unfold certTailBR1Den; norm_num)
  have hr2DR : (0 : ℝ) < (certTailBR2Den : ℝ) := Nat.cast_pos.mpr (by unfold certTailBR2Den; norm_num)
  have hR_r1 : certR < (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) := by
    unfold certR; rw [div_lt_div_iff₀ hRDR hr1DR]; exact_mod_cast hR_lt_r1
  have hr1_r2 : (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) < (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) := by
    rw [div_lt_div_iff₀ hr1DR hr2DR]; exact_mod_cast hr1_lt_r2
  have hr2_1 : (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) < 1 := (div_lt_one hr2DR).mpr (Nat.cast_lt.mpr hr2_lt_1)
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  have hr10 : 0 < (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ) := hR0.trans hR_r1
  have h1 : (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) ≤
      ∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k :=
    Finset.sum_le_sum fun i _ => by
      have ht_nn : 0 ≤ (certC68a.tRad i) ^ k := pow_nonneg (certQ_pos.le.trans (certC68a.htRad i).1) k
      calc certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k
          ≤ certC68a.wRad i * 1 * (certC68a.tRad i) ^ k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tailB_beta_le1 i) (certC68a.hwRad i)) ht_nn
        _ = certC68a.wRad i * (certC68a.tRad i) ^ k := by ring
  have htau_nn : 0 ≤ certC68a.tau k := by
    unfold HybridCert.tau
    exact div_nonneg (pow_nonneg hR0.le _) (by positivity)
  have hsum_tail_le := tailB_sum_tail_le hcut_le hR_lt_r1 hr1_lt_r2 hr2_lt_1 hmain_ok
  calc (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) + certC68a.nuHat k
      ≤ (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) + certC68a.nuHat k := by linarith
    _ ≤ ((∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ certKBTail) + certC68a.nuHat certKBTail) *
          certR ^ (k - certKBTail) := tailB_ratio_decay hk
    _ ≤ (certC68a.γR * (1 - (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ)) *
          ((certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) - (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) *
          ((certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) ^ certKBTail) *
          ((certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) ^ (k - certKBTail) := by
        refine mul_le_mul hsum_tail_le (pow_le_pow_left₀ hR0.le hR_r1.le _) (pow_nonneg hR0.le _) ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg certC68a.hγR (by linarith)) (by linarith)) (pow_nonneg hr10.le _)
    _ = certC68a.γR * (1 - (certTailBR2Num : ℝ) / (certTailBR2Den : ℝ)) *
          ((certTailBR2Num : ℝ) / (certTailBR2Den : ℝ) - (certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) *
          ((certTailBR1Num : ℝ) / (certTailBR1Den : ℝ)) ^ k := by
        rw [mul_assoc, ← pow_add, show certKBTail + (k - certKBTail) = k by omega]
    _ ≤ certC68a.JLower k := tailB_JL_lb hR_r1 hr1_r2 hr2_1 k
    _ ≤ certC68a.JLower k + certC68a.tau k := by linarith

/-! ### 5. Soundness of `checkBernBlockA` (deg 6) and `checkBernBlockB` (deg 8) -/

lemma foldl_bernStepA_sound (L span : Nat) (coef : Nat) (cLo cHi : Nat) (r : RadAtom)
    (_hcoef_nn : 0 ≤ coef) (hcLo_le : (cLo : ℝ) / (certLogScale : ℝ) ≤ (span : ℝ) * (-Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR)))
    (hlog_hi : (span : ℝ) * (-Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR)) ≤ (cHi : ℝ) / (certLogScale : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1) :
    let S := certScale
    let LS := certLogScale
    let step (st : List Int × Nat × Nat × Nat) (m : Nat) : List Int × Nat × Nat × Nat :=
      let (a, pLo, pHi, fact) := st
      let fact' := if m == 0 then 1 else fact * m
      let qLo : Int := if m % 2 == 0 then Int.ofNat (pLo / fact') else -(Int.ofNat (divCeil pHi fact'))
      let t0 := Int.ofNat (coef * (L + 1)) * qLo
      let t1 := Int.ofNat (coef * span) * qLo
      let a' := listSetAdd (listSetAdd a m t0) (m + 1) t1
      (a', (pLo * cLo) / LS, divCeil (pHi * cHi) LS, fact')
    ∀ (acc : List Int), acc.length = 7 →
      evalIntPoly ([0, 1, 2, 3, 4, 5].foldl step (acc, S, S, 1)).1 u ≤
        evalIntPoly acc u + (coef : ℝ) * (S : ℝ) *
          (((L : ℝ) + 1) + (span : ℝ) * u) *
          Real.exp (-(((span : ℝ) * (-Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR))) * u)) := by
  intro S LS step acc hlen
  set c := (span : ℝ) * (-Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR))
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hLSR : (0 : ℝ) < (LS : ℝ) := by unfold LS certLogScale; norm_num
  have hLS_pos : 0 < LS := by unfold LS certLogScale; norm_num
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) hLSR.le).trans hcLo_le
  have hlen_step : ∀ (a : List Int) (pL pH f m : Nat), (step (a, pL, pH, f) m).1.length = a.length := by
    intro a pL pH f m; simp [step, length_listSetAdd]
  have hstep_bd : ∀ (a : List Int) (pL pH f m : Nat), a.length = 7 → m < 6 →
      0 < f →
      (pL : ℝ) / (S : ℝ) ≤ c ^ m → c ^ m ≤ (pH : ℝ) / (S : ℝ) →
      let res := step (a, pL, pH, f) m
      let f' := if m == 0 then 1 else f * m
      evalIntPoly res.1 u ≤ evalIntPoly a u +
        (coef : ℝ) * (S : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * ((-c * u) ^ m / (f' : ℝ)) ∧
      (res.2.1 : ℝ) / (S : ℝ) ≤ c ^ (m + 1) ∧
      c ^ (m + 1) ≤ (res.2.2.1 : ℝ) / (S : ℝ) := by
    intro a pL pH f m ha hm hf hpL hpH
    have hf'_pos : 0 < (if m == 0 then 1 else f * m) := by
      cases m with
      | zero => simp
      | succ m' =>
        simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact Nat.mul_pos hf (Nat.succ_pos m')
    set f' := if m == 0 then 1 else f * m
    set qLo : Int := if m % 2 == 0 then Int.ofNat (pL / f') else -(Int.ofNat (divCeil pH f'))
    have hqLo : (qLo : ℝ) / (S : ℝ) ≤ (-c) ^ m / (f' : ℝ) := by
      dsimp only [qLo]
      by_cases hev : m % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast]
        have hneg : (-c) ^ m = c ^ m := by
          obtain ⟨t, ht⟩ := Nat.even_iff.mpr hev; rw [ht, ← two_mul, pow_mul, pow_mul]; simp
        rw [hneg]
        calc ((pL / f' : Nat) : ℝ) / (S : ℝ)
            ≤ ((pL : ℝ) / (f' : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div pL f') hSR.le
          _ = ((pL : ℝ) / (S : ℝ)) / (f' : ℝ) := by ring
          _ ≤ c ^ m / (f' : ℝ) := div_le_div_of_nonneg_right hpL (Nat.cast_nonneg _)
      · have hodd : m % 2 = 1 := by omega
        have hbeq : (m % 2 == 0) = false := by simp [hodd]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
        have hneg : (-c) ^ m = -(c ^ m) := by
          have : Odd m := Nat.odd_iff.mpr hodd; exact this.neg_pow c
        rw [hneg, neg_div, neg_div]
        refine neg_le_neg ?_
        calc c ^ m / (f' : ℝ) ≤ ((pH : ℝ) / (S : ℝ)) / (f' : ℝ) := div_le_div_of_nonneg_right hpH (Nat.cast_nonneg _)
          _ = ((pH : ℝ) / (f' : ℝ)) / (S : ℝ) := by ring
          _ ≤ ((divCeil pH f' : Nat) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (real_div_le_divCeil pH hf'_pos) hSR.le
    have hev_a : evalIntPoly (step (a, pL, pH, f) m).1 u =
        evalIntPoly a u + (coef : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * (qLo : ℝ) * u ^ m := by
      dsimp only [step]
      rw [evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, ha]; omega),
        evalIntPoly_listSetAdd _ (by rw [ha]; omega)]
      simp only [Int.ofNat_eq_natCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      change evalIntPoly a u + _ * (qLo : ℝ) * u ^ m + _ * (qLo : ℝ) * (u ^ m * u) = _
      push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hev_a]
      have hfac : 0 ≤ (coef : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * u ^ m := by positivity
      have h := mul_le_mul_of_nonneg_left hqLo hfac
      have hr : (coef : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * u ^ m * ((qLo : ℝ) / (S : ℝ)) =
          (coef : ℝ) * (qLo : ℝ) / (S : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * u ^ m := by ring
      have h2 := mul_le_mul_of_nonneg_right h hSR.le
      calc evalIntPoly a u + (coef : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * (qLo : ℝ) * u ^ m
          = evalIntPoly a u + (coef : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * u ^ m * ((qLo : ℝ) / (S : ℝ)) * (S : ℝ) := by
              field_simp [hSR.ne']
        _ ≤ evalIntPoly a u + (coef : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * u ^ m * ((-c) ^ m / (f' : ℝ)) * (S : ℝ) := by
              linarith
        _ = evalIntPoly a u + (coef : ℝ) * (S : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) * ((-c * u) ^ m / (f' : ℝ)) := by
              rw [mul_pow]; ring
    · rw [pow_succ]
      calc (((pL * cLo) / LS : Nat) : ℝ) / (S : ℝ)
          ≤ ((pL * cLo : Nat) : ℝ) / (LS : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = ((pL : ℝ) / (S : ℝ)) * ((cLo : ℝ) / (LS : ℝ)) := by push_cast; ring
        _ ≤ c ^ m * c := mul_le_mul hpL hcLo_le (by positivity) (pow_nonneg hc0 m)
    · rw [pow_succ]
      calc c ^ m * c ≤ ((pH : ℝ) / (S : ℝ)) * ((cHi : ℝ) / (LS : ℝ)) :=
            mul_le_mul hpH hlog_hi hc0 (by positivity)
        _ = ((pH * cHi : Nat) : ℝ) / (LS : ℝ) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (pH * cHi) LS : Nat) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (real_div_le_divCeil _ hLS_pos) hSR.le
  simp only [List.foldl_cons, List.foldl_nil]
  have h0 := hstep_bd acc S S 1 0 hlen (by norm_num) (by norm_num) (by rw [div_self hSR.ne']; simp) (by rw [div_self hSR.ne']; simp)
  set s1 := step (acc, S, S, 1) 0
  have hl1 : s1.1.length = 7 := by rw [hlen_step, hlen]
  have h1 := hstep_bd s1.1 s1.2.1 s1.2.2.1 s1.2.2.2 1 hl1 (by norm_num) (by dsimp only [s1, step]; norm_num) h0.2.1 h0.2.2
  set s2 := step s1 1
  have hl2 : s2.1.length = 7 := by rw [hlen_step, hl1]
  have h2 := hstep_bd s2.1 s2.2.1 s2.2.2.1 s2.2.2.2 2 hl2 (by norm_num) (by dsimp only [s2, s1, step]; norm_num) h1.2.1 h1.2.2
  set s3 := step s2 2
  have hl3 : s3.1.length = 7 := by rw [hlen_step, hl2]
  have h3 := hstep_bd s3.1 s3.2.1 s3.2.2.1 s3.2.2.2 3 hl3 (by norm_num) (by dsimp only [s3, s2, s1, step]; norm_num) h2.2.1 h2.2.2
  set s4 := step s3 3
  have hl4 : s4.1.length = 7 := by rw [hlen_step, hl3]
  have h4 := hstep_bd s4.1 s4.2.1 s4.2.2.1 s4.2.2.2 4 hl4 (by norm_num) (by dsimp only [s4, s3, s2, s1, step]; norm_num) h3.2.1 h3.2.2
  set s5 := step s4 4
  have hl5 : s5.1.length = 7 := by rw [hlen_step, hl4]
  have h5 := hstep_bd s5.1 s5.2.1 s5.2.2.1 s5.2.2.2 5 hl5 (by norm_num) (by dsimp only [s5, s4, s3, s2, s1, step]; norm_num) h4.2.1 h4.2.2
  have ht := exp_neg_ge_taylor5 (mul_nonneg hc0 hu0)
  simp only [show s1.2.2.2 = 1 by rfl, show s2.2.2.2 = 1 by rfl, show s3.2.2.2 = 2 by rfl,
    show s4.2.2.2 = 6 by rfl, show s5.2.2.2 = 24 by rfl] at h0 h1 h2 h3 h4 h5
  have hsum : evalIntPoly (step s5 5).1 u ≤ evalIntPoly acc u + (coef : ℝ) * (S : ℝ) *
      (((L : ℝ) + 1) + (span : ℝ) * u) *
      (1 - c * u + (c * u) ^ 2 / 2 - (c * u) ^ 3 / 6 + (c * u) ^ 4 / 24 - (c * u) ^ 5 / 120) := by
    have h0' := h0.1; have h1' := h1.1; have h2' := h2.1; have h3' := h3.1; have h4' := h4.1; have h5' := h5.1
    change evalIntPoly (step s5 5).1 u ≤ _ at h5'
    norm_num at h0' h1' h2' h3' h4' h5'
    have hchain : evalIntPoly (step s5 5).1 u ≤ evalIntPoly acc u +
        (coef : ℝ) * (S : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) *
          (1 + (-c * u) + (-c * u) ^ 2 / 2 +
            (-c * u) ^ 3 / 6 + (-c * u) ^ 4 / 24 + (-c * u) ^ 5 / 120) := by
      linarith [h0', h1', h2', h3', h4', h5']
    exact hchain.trans_eq (by ring)
  have hfac_nn : 0 ≤ (coef : ℝ) * (S : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) := by positivity
  calc evalIntPoly (step s5 5).1 u
      ≤ _ := hsum
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hfac_nn)

lemma bernBlockA_sound {L U : Nat} (hok : checkBernBlockA (L, U) = true)
    (hL_lt : L < 2 ^ 24)
    {k : Nat} (hLk : L ≤ k) (hkU : k ≤ U) :
    certC68a.tau k ≤ (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) + certC68a.nuHat k := by
  unfold checkBernBlockA at hok
  by_cases hUL : U < L
  · simp [hUL] at hok
  simp only [hUL, ↓reduceIte, List.all_eq_true, decide_eq_true_eq] at hok
  have hS_pos : 0 < certScale := certScale_pos
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr hS_pos
  have hWSR : (0 : ℝ) < (certWScale : ℝ) := Nat.cast_pos.mpr certWScale_pos
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos'
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  set span : Nat := U - L
  set u : ℝ := if span = 0 then 0 else ((k - L : Nat) : ℝ) / (span : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; split_ifs <;> positivity
  have hu1 : u ≤ 1 := by
    dsimp only [u]; split_ifs with h0
    · norm_num
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]; exact_mod_cast (by omega : k - L ≤ span)
  have hk_eq : (k : ℝ) = (L : ℝ) + (span : ℝ) * u := by
    dsimp only [u]; split_ifs with h0
    · have : k = L := by omega
      rw [this]; simp
    · have hsp : (span : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp [hsp]; exact_mod_cast (show k = L + (k - L) by omega)
  set p0 : List Int := [-(Int.ofNat (certRNum * (certWScale * certScale * certScale) / certRDen)), 0, 0, 0, 0, 0, 0]
  have hp0_len : p0.length = 7 := rfl
  have hp0_ev : evalIntPoly p0 u ≤ -(certR * ((certWScale * certScale * certScale : Nat) : ℝ)) := by
    unfold evalIntPoly; simp [p0, listGetInt, Finset.sum_range_succ]
    unfold certR
    have hexact : certRNum * (certWScale * certScale * certScale) % certRDen = 0 := by decide +kernel
    have hdiv_eq : ((certRNum * (certWScale * certScale * certScale) / certRDen : Nat) : ℝ) =
        (certRNum : ℝ) / (certRDen : ℝ) * ((certWScale * certScale * certScale : Nat) : ℝ) := by
      have hm := Nat.div_add_mod (certRNum * (certWScale * certScale * certScale)) certRDen
      rw [hexact, add_zero] at hm
      have hmR : (certRDen : ℝ) * ((certRNum * (certWScale * certScale * certScale) / certRDen : Nat) : ℝ) =
          (certRNum : ℝ) * ((certWScale * certScale * certScale : Nat) : ℝ) := by exact_mod_cast hm
      field_simp [hRDR.ne']; linarith
    push_cast at hdiv_eq ⊢
    exact le_of_eq hdiv_eq.symm
  have hfold_rad : ∀ (rs : List RadAtom) (acc : List Int) (sumR : ℝ),
      (∀ r ∈ rs, r ∈ certRadAtoms) →
      acc.length = 7 →
      evalIntPoly acc u ≤ sumR →
      let pFinal := rs.foldl (fun a r =>
        if r.tNum * certRDen == certRNum * r.tDen then
          listSetAdd (listSetAdd a 0 (Int.ofNat (r.W * certScale * certScale * (L + 1))))
            1 (Int.ofNat (r.W * certScale * certScale * span))
        else
          let rn := r.tNum * certRDen; let rd := r.tDen * certRNum
          let (rLo, _) := powBounds certScale ((rn * certScale) / rd) (divCeil (rn * certScale) rd) L
          let coef := r.W * rLo
          if coef == 0 then a
          else
            let cLo := span * r.nlLo; let cHi := span * r.nlHi
            let step (st : List Int × Nat × Nat × Nat) (m : Nat) : List Int × Nat × Nat × Nat :=
              let (aa, pLo, pHi, fact) := st
              let fact' := if m == 0 then 1 else fact * m
              let qLo : Int := if m % 2 == 0 then Int.ofNat (pLo / fact') else -(Int.ofNat (divCeil pHi fact'))
              (listSetAdd (listSetAdd aa m (Int.ofNat (coef * (L + 1)) * qLo)) (m + 1) (Int.ofNat (coef * span) * qLo),
                (pLo * cLo) / certLogScale, divCeil (pHi * cHi) certLogScale, fact')
            ([0, 1, 2, 3, 4, 5].foldl step (a, certScale, certScale, 1)).1) acc
      pFinal.length = 7 ∧
      evalIntPoly pFinal u ≤ sumR + ((certWScale * certScale * certScale : Nat) : ℝ) *
        ((k : ℝ) + 1) * (rs.map fun r => ((r.W : ℝ) / (certWScale : ℝ)) *
          (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k).sum := by
    intro rs
    induction rs with
    | nil => intro acc sumR _ hlen hev; simpa using And.intro hlen hev
    | cons r rest ih =>
      intro acc sumR hmem hlen hev
      have hr_mem := hmem r List.mem_cons_self
      have hprop := certRadAtoms_valid_props r hr_mem
      have htDR : (0 : ℝ) < (r.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
      have hratio_nn : 0 ≤ ((r.tNum : ℝ) / (r.tDen : ℝ)) / certR := by positivity
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hReq : r.tNum * certRDen = certRNum * r.tDen
      · simp only [hReq, beq_self_eq_true, ↓reduceIte]
        have hr_eq1 : ((r.tNum : ℝ) / (r.tDen : ℝ)) / certR = 1 := by
          change ((r.tNum : ℝ) / (r.tDen : ℝ)) / ((certRNum : ℝ) / (certRDen : ℝ)) = 1
          rw [div_eq_one_iff_eq (div_ne_zero (Nat.cast_ne_zero.mpr certRNum_pos'.ne') hRDR.ne'),
            div_eq_div_iff htDR.ne' hRDR.ne']; exact_mod_cast hReq
        have hl' : (listSetAdd (listSetAdd acc 0 (Int.ofNat (r.W * certScale * certScale * (L + 1))))
            1 (Int.ofNat (r.W * certScale * certScale * span))).length = 7 := by
          simp [length_listSetAdd, hlen]
        have hev' : evalIntPoly (listSetAdd (listSetAdd acc 0 (Int.ofNat (r.W * certScale * certScale * (L + 1))))
            1 (Int.ofNat (r.W * certScale * certScale * span))) u ≤
            sumR + ((certWScale * certScale * certScale : Nat) : ℝ) * ((k : ℝ) + 1) *
              (((r.W : ℝ) / (certWScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k) := by
          rw [evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, hlen]; norm_num),
            evalIntPoly_listSetAdd _ (by rw [hlen]; norm_num), hr_eq1, one_pow, mul_one]
          have hterm_eq : ((Int.ofNat (r.W * certScale * certScale * (L + 1)) : Int) : ℝ) * u ^ 0 +
              ((Int.ofNat (r.W * certScale * certScale * span) : Int) : ℝ) * u ^ 1 =
              ((certWScale * certScale * certScale : Nat) : ℝ) * ((k : ℝ) + 1) *
                ((r.W : ℝ) / (certWScale : ℝ)) := by
            calc ((Int.ofNat (r.W * certScale * certScale * (L + 1)) : Int) : ℝ) * u ^ 0 +
                  ((Int.ofNat (r.W * certScale * certScale * span) : Int) : ℝ) * u ^ 1
                = (r.W : ℝ) * (certScale : ℝ) * (certScale : ℝ) * (((L : ℝ) + (span : ℝ) * u) + 1) := by
                    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, pow_zero, mul_one, pow_one]
                    push_cast; ring
              _ = (r.W : ℝ) * (certScale : ℝ) * (certScale : ℝ) * ((k : ℝ) + 1) := by rw [hk_eq]
              _ = ((certWScale * certScale * certScale : Nat) : ℝ) * ((k : ℝ) + 1) *
                    ((r.W : ℝ) / (certWScale : ℝ)) := by
                    push_cast; field_simp [hWSR.ne']
          rw [add_assoc, hterm_eq]
          exact add_le_add hev le_rfl
        have hrec := ih _ _ (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hl' hev'
        exact ⟨hrec.1, hrec.2.trans (le_of_eq (by ring))⟩
      · have hbeq : (r.tNum * certRDen == certRNum * r.tDen) = false := beq_false_of_ne hReq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        set rn := r.tNum * certRDen; set rd := r.tDen * certRNum
        have hRN0 : 0 < certRNum := certRNum_pos'
        have hpb := (powBounds_sound (n := L) hS_pos hL_lt hratio_nn
          (by
            calc (((rn * certScale) / rd : Nat) : ℝ) / (certScale : ℝ)
                ≤ ((rn * certScale : Nat) : ℝ) / (rd : ℝ) / (certScale : ℝ) :=
                  div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
              _ = ((r.tNum : ℝ) / (r.tDen : ℝ)) / certR := by
                  unfold certR; dsimp only [rn, rd]; push_cast
                  field_simp [hSR.ne', htDR.ne', hRDR.ne', Nat.cast_ne_zero.mpr hRN0.ne'])
          (by
            calc ((r.tNum : ℝ) / (r.tDen : ℝ)) / certR
                = ((rn * certScale : Nat) : ℝ) / (rd : ℝ) / (certScale : ℝ) := by
                    unfold certR; dsimp only [rn, rd]; push_cast
                    field_simp [hSR.ne', htDR.ne', hRDR.ne', Nat.cast_ne_zero.mpr hRN0.ne']
              _ ≤ ((divCeil (rn * certScale) rd : Nat) : ℝ) / (certScale : ℝ) :=
                  div_le_div_of_nonneg_right (real_div_le_divCeil _ (Nat.mul_pos hprop.1 hRN0)) hSR.le)).1
        set rLo := (powBounds certScale ((rn * certScale) / rd) (divCeil (rn * certScale) rd) L).1
        set coef := r.W * rLo
        by_cases hc0 : coef = 0
        · simp only [hc0, beq_self_eq_true, ↓reduceIte]
          have hnn : 0 ≤ ((certWScale * certScale * certScale : Nat) : ℝ) * ((k : ℝ) + 1) *
              (((r.W : ℝ) / (certWScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k) := by positivity
          have hrec := ih acc
            (sumR + ((certWScale * certScale * certScale : Nat) : ℝ) * ((k : ℝ) + 1) *
              (((r.W : ℝ) / (certWScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k))
            (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hlen (by linarith)
          exact ⟨hrec.1, hrec.2.trans (le_of_eq (by ring))⟩
        · have hcb : (coef == 0) = false := beq_false_of_ne hc0
          simp only [hcb, Bool.false_eq_true, ↓reduceIte]
          have hlog_lo := hprop.2.2.2.2.2.2.1
          have hlog_hi := hprop.2.2.2.2.2.2.2
          have hratio_pos : 0 < ((r.tNum : ℝ) / (r.tDen : ℝ)) / certR :=
            lt_of_lt_of_le (Real.exp_pos _) hlog_lo
          have hnl_lo : -Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ≤ (r.nlHi : ℝ) / (certLogScale : ℝ) := by
            have := Real.log_le_log (Real.exp_pos _) hlog_lo
            rw [Real.log_exp] at this
            change _ ≤ Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) at this
            linarith
          have hnl_hi : (r.nlLo : ℝ) / (certLogScale : ℝ) ≤ -Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) := by
            have := Real.log_le_log hratio_pos hlog_hi
            rw [Real.log_exp] at this
            change Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ≤ _ at this
            linarith
          have hstep := foldl_bernStepA_sound L span coef (span * r.nlLo) (span * r.nlHi) r (Nat.zero_le _)
            (by push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnl_hi (Nat.cast_nonneg _))
            (by push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnl_lo (Nat.cast_nonneg _))
            hu0 hu1 acc hlen
          have hpow_eq : (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k =
              (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ L *
              Real.exp (-(((span : ℝ) * (-Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR))) * u)) := by
            rw [show (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k =
                Real.exp ((k : ℝ) * Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR)) by
                rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos, Real.rpow_natCast],
              show (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ L =
                Real.exp ((L : ℝ) * Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR)) by
                rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos, Real.rpow_natCast],
              ← Real.exp_add, hk_eq]; congr 1; ring
          have hcoef_le : (coef : ℝ) * (certScale : ℝ) ≤
              ((certWScale * certScale * certScale : Nat) : ℝ) *
                ((r.W : ℝ) / (certWScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ L := by
            dsimp only [coef]; push_cast
            have := mul_le_mul_of_nonneg_left hpb (by positivity : (0 : ℝ) ≤ (r.W : ℝ) * (certScale : ℝ) * (certScale : ℝ))
            calc (r.W : ℝ) * (rLo : ℝ) * (certScale : ℝ)
                = (r.W : ℝ) * (certScale : ℝ) * (certScale : ℝ) * ((rLo : ℝ) / (certScale : ℝ)) := by
                    field_simp [hSR.ne']
              _ ≤ (r.W : ℝ) * (certScale : ℝ) * (certScale : ℝ) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ L := this
              _ = _ := by field_simp [hWSR.ne']
          have hterm_le : (coef : ℝ) * (certScale : ℝ) * (((L : ℝ) + 1) + (span : ℝ) * u) *
                Real.exp (-(((span : ℝ) * (-Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR))) * u)) ≤
              ((certWScale * certScale * certScale : Nat) : ℝ) * ((k : ℝ) + 1) *
                (((r.W : ℝ) / (certWScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k) := by
            have hk1 : ((L : ℝ) + 1) + (span : ℝ) * u = (k : ℝ) + 1 := by linarith [hk_eq]
            rw [hk1, hpow_eq]
            have := mul_le_mul_of_nonneg_right hcoef_le (by positivity :
              0 ≤ ((k : ℝ) + 1) * Real.exp (-(((span : ℝ) * (-Real.log (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR))) * u)))
            linarith
          have hl' : ([0, 1, 2, 3, 4, 5].foldl (fun (st : List Int × Nat × Nat × Nat) (m : Nat) =>
              let (aa, pLo, pHi, fact) := st
              let fact' := if m == 0 then 1 else fact * m
              let qLo : Int := if m % 2 == 0 then Int.ofNat (pLo / fact') else -(Int.ofNat (divCeil pHi fact'))
              (listSetAdd (listSetAdd aa m (Int.ofNat (coef * (L + 1)) * qLo)) (m + 1) (Int.ofNat (coef * span) * qLo),
                (pLo * (span * r.nlLo)) / certLogScale, divCeil (pHi * (span * r.nlHi)) certLogScale, fact'))
              (acc, certScale, certScale, 1)).1.length = 7 := by
            simp only [List.foldl_cons, List.foldl_nil, length_listSetAdd, hlen]
          have hrec := ih _
            (sumR + ((certWScale * certScale * certScale : Nat) : ℝ) * ((k : ℝ) + 1) *
              (((r.W : ℝ) / (certWScale : ℝ)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k))
            (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hl' (by linarith)
          exact ⟨hrec.1, hrec.2.trans (le_of_eq (by ring))⟩
  have hmain := hfold_rad certRadAtoms p0 (-(certR * ((certWScale * certScale * certScale : Nat) : ℝ)))
    (fun _ h => h) hp0_len hp0_ev
  have hbpos := bernstein_pos_deg6 hmain.1 (fun j hj => by
    have hj_mem : j ∈ [0, 1, 2, 3, 4, 5, 6] := by
      have := Finset.mem_range.mp hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact hok j hj_mem) hu0 hu1
  have hrad_eq : (certRadAtoms.map fun r => ((r.W : ℝ) / (certWScale : ℝ)) *
        (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k).sum =
      (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) / certR ^ k := by
    rw [Finset.sum_div]
    rw [show (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k / certR ^ k) =
      (certRadAtoms.map fun r => ((r.W : ℝ) / (certWScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k / certR ^ k).sum from
        fin_sum_eq_list_map_sum' certRadAtoms (fun r => ((r.W : ℝ) / (certWScale : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k / certR ^ k)]
    simp only [div_pow, mul_div_assoc]
  rw [hrad_eq] at hmain
  have hSC_pos : (0 : ℝ) < ((certWScale * certScale * certScale : Nat) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos certWScale_pos hS_pos) hS_pos)
  have hnn_ineq : 0 ≤ ((k : ℝ) + 1) * ((∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) / certR ^ k) - certR := by
    have : 0 ≤ ((certWScale * certScale * certScale : Nat) : ℝ) *
        (((k : ℝ) + 1) * ((∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) / certR ^ k) - certR) := by
      linarith [hmain.2, hbpos]
    exact nonneg_of_mul_nonneg_right this hSC_pos
  unfold HybridCert.tau
  change certR ^ (k + 1) / ((k : ℝ) + 1) ≤ _
  rw [pow_succ', div_le_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hnn_ineq (pow_nonneg hR0.le k)
  have hcancel : (∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k) / certR ^ k * certR ^ k =
      ∑ i : Fin certC68a.nRad, certC68a.wRad i * (certC68a.tRad i) ^ k :=
    div_mul_cancel₀ _ (pow_pos hR0 k).ne'
  nlinarith [certC68a.nuHat_nonneg k]

lemma foldl_bernB_expPos_sound (L span : Nat) (invRL1Lo : Nat) (cRLo : Nat)
    (hinv : (invRL1Lo : ℝ) / (certScale : ℝ) ≤ certR⁻¹ ^ (L + 1))
    (hcR : (cRLo : ℝ) / (certLogScale : ℝ) ≤ (span : ℝ) * (-Real.log certR))
    {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
    (acc : List Int) (hlen : acc.length = 9) :
    let S := certScale; let SB := certScaleB; let _LS := certLogScale
    let GD := certGammaDen; let _GN := certGammaNum; let RD := certRDen; let WS := certWScale
    let p := ([0, 1, 2, 3, 4, 5, 6, 7, 8].foldl (bernBExpPosStep invRL1Lo cRLo) (acc, S, 1)).1
    p.length = 9 ∧
    evalIntPoly p u ≤ evalIntPoly acc u +
      ((GD * RD * WS * SB * S : Nat) : ℝ) * certC68a.γR *
      certR⁻¹ ^ (L + 1) * Real.exp (((span : ℝ) * (-Real.log certR)) * u) := by
  intro S SB LS GD GN RD WS p
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hLSR : (0 : ℝ) < (LS : ℝ) := by unfold LS certLogScale; norm_num
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  set cR := (span : ℝ) * (-Real.log certR)
  have hcR0 : 0 ≤ cR := (div_nonneg (Nat.cast_nonneg _) hLSR.le).trans hcR
  set step : (List Int × Nat × Nat) → Nat → (List Int × Nat × Nat) :=
    bernBExpPosStep invRL1Lo cRLo
  have hstep_bd : ∀ (a : List Int) (powLo f m : Nat), a.length = 9 → m < 9 → 0 < f →
      (powLo : ℝ) / (S : ℝ) ≤ cR ^ m →
      let res := step (a, powLo, f) m
      let f' := if m == 0 then 1 else f * m
      res.1.length = 9 ∧
      evalIntPoly res.1 u ≤ evalIntPoly a u +
        ((GD * RD * WS * SB * S : Nat) : ℝ) * certC68a.γR * certR⁻¹ ^ (L + 1) * ((cR * u) ^ m / (f' : ℝ)) ∧
      (res.2.1 : ℝ) / (S : ℝ) ≤ cR ^ (m + 1) := by
    intro a powLo f m ha hm hf hpow
    have hf'_pos : 0 < (if m == 0 then 1 else f * m) := by
      cases m with
      | zero => simp
      | succ m' =>
        simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact Nat.mul_pos hf (Nat.succ_pos m')
    set f' := if m == 0 then 1 else f * m
    set qLo := powLo / f'
    have hqLo : (qLo : ℝ) / (S : ℝ) ≤ cR ^ m / (f' : ℝ) := by
      calc (qLo : ℝ) / (S : ℝ)
          ≤ ((powLo : ℝ) / (f' : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = ((powLo : ℝ) / (S : ℝ)) / (f' : ℝ) := by ring
        _ ≤ cR ^ m / (f' : ℝ) := div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
    have hterm : (((GN * RD * WS * SB * invRL1Lo * qLo) / S : Nat) : ℝ) ≤
        ((GD * RD * WS * SB * S : Nat) : ℝ) * certC68a.γR * certR⁻¹ ^ (L + 1) * (cR ^ m / (f' : ℝ)) := by
      have hgDR : (0 : ℝ) < (GD : ℝ) := Nat.cast_pos.mpr certGammaDen_pos'
      calc (((GN * RD * WS * SB * invRL1Lo * qLo) / S : Nat) : ℝ)
          ≤ ((GN * RD * WS * SB * invRL1Lo * qLo : Nat) : ℝ) / (S : ℝ) := nat_div_le_real_div _ _
        _ = ((GD * RD * WS * SB * S : Nat) : ℝ) * ((GN : ℝ) / (GD : ℝ)) *
              ((invRL1Lo : ℝ) / (S : ℝ)) * ((qLo : ℝ) / (S : ℝ)) := by
            push_cast; field_simp [hgDR.ne', hSR.ne']
        _ ≤ ((GD * RD * WS * SB * S : Nat) : ℝ) * ((GN : ℝ) / (GD : ℝ)) *
              certR⁻¹ ^ (L + 1) * (cR ^ m / (f' : ℝ)) := by
            have h1 := mul_le_mul hinv hqLo (div_nonneg (Nat.cast_nonneg _) hSR.le) (pow_nonneg (inv_nonneg.mpr hR0.le) _)
            have hfac_nn : 0 ≤ ((GD * RD * WS * SB * S : Nat) : ℝ) * ((GN : ℝ) / (GD : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) hgDR.le)
            calc ((GD * RD * WS * SB * S : Nat) : ℝ) * ((GN : ℝ) / (GD : ℝ)) * ((invRL1Lo : ℝ) / (S : ℝ)) * ((qLo : ℝ) / (S : ℝ))
                = (((GD * RD * WS * SB * S : Nat) : ℝ) * ((GN : ℝ) / (GD : ℝ))) * (((invRL1Lo : ℝ) / (S : ℝ)) * ((qLo : ℝ) / (S : ℝ))) := by ring
              _ ≤ (((GD * RD * WS * SB * S : Nat) : ℝ) * ((GN : ℝ) / (GD : ℝ))) * (certR⁻¹ ^ (L + 1) * (cR ^ m / (f' : ℝ))) :=
                  mul_le_mul_of_nonneg_left h1 hfac_nn
              _ = _ := by ring
    refine ⟨by simp [step, bernBExpPosStep, length_listSetAdd, ha], ?_, ?_⟩
    · dsimp only [step, bernBExpPosStep]; rw [evalIntPoly_listSetAdd _ (by rw [ha]; omega)]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      have hmul := mul_le_mul_of_nonneg_right hterm (pow_nonneg hu0 m)
      have hr : (cR ^ m / (f' : ℝ)) * u ^ m = (cR * u) ^ m / (f' : ℝ) := by rw [mul_pow]; ring
      change evalIntPoly a u + ((GN * RD * WS * SB * invRL1Lo * qLo) / S : Nat) * u ^ m ≤ _
      calc evalIntPoly a u + ((GN * RD * WS * SB * invRL1Lo * qLo) / S : Nat) * u ^ m
          ≤ evalIntPoly a u + ((GD * RD * WS * SB * S : Nat) : ℝ) * certC68a.γR * certR⁻¹ ^ (L + 1) * (cR ^ m / (f' : ℝ)) * u ^ m :=
            add_le_add le_rfl hmul
        _ = evalIntPoly a u + ((GD * RD * WS * SB * S : Nat) : ℝ) * certC68a.γR * certR⁻¹ ^ (L + 1) * ((cR * u) ^ m / (f' : ℝ)) := by
            rw [← hr]; ring
    · rw [pow_succ]
      calc (((powLo * cRLo) / LS : Nat) : ℝ) / (S : ℝ)
          ≤ ((powLo * cRLo : Nat) : ℝ) / (LS : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = ((powLo : ℝ) / (S : ℝ)) * ((cRLo : ℝ) / (LS : ℝ)) := by push_cast; ring
        _ ≤ cR ^ m * cR := mul_le_mul hpow hcR (by positivity) (pow_nonneg hcR0 m)
  dsimp only [p]; simp only [List.foldl_cons, List.foldl_nil]
  have h0 := hstep_bd acc S 1 0 hlen (by norm_num) (by norm_num) (by rw [div_self hSR.ne']; simp)
  set s1 := step (acc, S, 1) 0
  have hs1_f : s1.2.2 = 1 := by simp only [s1, step, bernBExpPosStep]; norm_num
  have h1 := hstep_bd s1.1 s1.2.1 s1.2.2 1 h0.1 (by norm_num) (by rw [hs1_f]; norm_num) h0.2.2
  set s2 := step s1 1
  have hs2_f : s2.2.2 = 1 := by simp only [s2, step, bernBExpPosStep, hs1_f]; norm_num
  have h2 := hstep_bd s2.1 s2.2.1 s2.2.2 2 h1.1 (by norm_num) (by rw [hs2_f]; norm_num) h1.2.2
  set s3 := step s2 2
  have hs3_f : s3.2.2 = 2 := by simp only [s3, step, bernBExpPosStep, hs2_f]; norm_num
  have h3 := hstep_bd s3.1 s3.2.1 s3.2.2 3 h2.1 (by norm_num) (by rw [hs3_f]; norm_num) h2.2.2
  set s4 := step s3 3
  have hs4_f : s4.2.2 = 6 := by simp only [s4, step, bernBExpPosStep, hs3_f]; norm_num
  have h4 := hstep_bd s4.1 s4.2.1 s4.2.2 4 h3.1 (by norm_num) (by rw [hs4_f]; norm_num) h3.2.2
  set s5 := step s4 4
  have hs5_f : s5.2.2 = 24 := by simp only [s5, step, bernBExpPosStep, hs4_f]; norm_num
  have h5 := hstep_bd s5.1 s5.2.1 s5.2.2 5 h4.1 (by norm_num) (by rw [hs5_f]; norm_num) h4.2.2
  set s6 := step s5 5
  have hs6_f : s6.2.2 = 120 := by simp only [s6, step, bernBExpPosStep, hs5_f]; norm_num
  have h6 := hstep_bd s6.1 s6.2.1 s6.2.2 6 h5.1 (by norm_num) (by rw [hs6_f]; norm_num) h5.2.2
  set s7 := step s6 6
  have hs7_f : s7.2.2 = 720 := by simp only [s7, step, bernBExpPosStep, hs6_f]; norm_num
  have h7 := hstep_bd s7.1 s7.2.1 s7.2.2 7 h6.1 (by norm_num) (by rw [hs7_f]; norm_num) h6.2.2
  set s8 := step s7 7
  have hs8_f : s8.2.2 = 5040 := by simp only [s8, step, bernBExpPosStep, hs7_f]; norm_num
  have h8 := hstep_bd s8.1 s8.2.1 s8.2.2 8 h7.1 (by norm_num) (by rw [hs8_f]; norm_num) h7.2.2
  refine ⟨h8.1, ?_⟩
  have ht := exp_pos_ge_taylor8 (mul_nonneg hcR0 hu0)
  let K : ℝ := ((GD * RD * WS * SB * S : Nat) : ℝ) * certC68a.γR * certR⁻¹ ^ (L + 1)
  have hfac_nn : 0 ≤ K := by have := certC68a.hγR; dsimp only [K]; positivity
  have h0' : evalIntPoly s1.1 u ≤ evalIntPoly acc u + K := by
    refine h0.2.1.trans_eq ?_; dsimp only [K]; norm_num
  have h1' : evalIntPoly s2.1 u ≤ evalIntPoly s1.1 u + K * (cR * u) := by
    refine h1.2.1.trans_eq ?_; dsimp only [K]; rw [hs1_f]; norm_num
  have h2' : evalIntPoly s3.1 u ≤ evalIntPoly s2.1 u + K * ((cR * u) ^ 2 / 2) := by
    refine h2.2.1.trans_eq ?_; dsimp only [K]; rw [hs2_f]; norm_num
  have h3' : evalIntPoly s4.1 u ≤ evalIntPoly s3.1 u + K * ((cR * u) ^ 3 / 6) := by
    refine h3.2.1.trans_eq ?_; dsimp only [K]; rw [hs3_f]; norm_num
  have h4' : evalIntPoly s5.1 u ≤ evalIntPoly s4.1 u + K * ((cR * u) ^ 4 / 24) := by
    refine h4.2.1.trans_eq ?_; dsimp only [K]; rw [hs4_f]; norm_num
  have h5' : evalIntPoly s6.1 u ≤ evalIntPoly s5.1 u + K * ((cR * u) ^ 5 / 120) := by
    refine h5.2.1.trans_eq ?_; dsimp only [K]; rw [hs5_f]; norm_num
  have h6' : evalIntPoly s7.1 u ≤ evalIntPoly s6.1 u + K * ((cR * u) ^ 6 / 720) := by
    refine h6.2.1.trans_eq ?_; dsimp only [K]; rw [hs6_f]; norm_num
  have h7' : evalIntPoly s8.1 u ≤ evalIntPoly s7.1 u + K * ((cR * u) ^ 7 / 5040) := by
    refine h7.2.1.trans_eq ?_; dsimp only [K]; rw [hs7_f]; norm_num
  have h8' : evalIntPoly (step s8 8).1 u ≤ evalIntPoly s8.1 u + K * ((cR * u) ^ 8 / 40320) := by
    refine h8.2.1.trans_eq ?_; dsimp only [K]; rw [hs8_f]; norm_num
  have hchain : evalIntPoly (step s8 8).1 u ≤ evalIntPoly acc u +
      K * (1 + cR * u + (cR * u) ^ 2 / 2 + (cR * u) ^ 3 / 6 + (cR * u) ^ 4 / 24 +
        (cR * u) ^ 5 / 120 + (cR * u) ^ 6 / 720 + (cR * u) ^ 7 / 5040 + (cR * u) ^ 8 / 40320) := by
    have hsum : evalIntPoly (step s8 8).1 u ≤
        evalIntPoly acc u + K + K * (cR * u) + K * ((cR * u) ^ 2 / 2) + K * ((cR * u) ^ 3 / 6) +
          K * ((cR * u) ^ 4 / 24) + K * ((cR * u) ^ 5 / 120) + K * ((cR * u) ^ 6 / 720) +
          K * ((cR * u) ^ 7 / 5040) + K * ((cR * u) ^ 8 / 40320) := by
      linarith [h0', h1', h2', h3', h4', h5', h6', h7', h8']
    exact hsum.trans_eq (by ring)
  exact hchain.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hfac_nn))

lemma foldl_bernB_expNeg_sound (A0 A1 A2 coef cLo cHi : Nat) (c : ℝ)
    (hcLo : (cLo : ℝ) / (certLogScale : ℝ) ≤ c)
    (hcHi : c ≤ (cHi : ℝ) / (certLogScale : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (_hu1 : u ≤ 1)
    (acc : List Int) (hlen : acc.length = 9) :
    let S := certScale; let _LS := certLogScale
    let step : List Int × Nat × Nat × Nat → Nat → List Int × Nat × Nat × Nat :=
      bernBExpNegStep A0 A1 A2 coef cLo cHi
    let p := ([0, 1, 2, 3, 4, 5, 6].foldl step (acc, S, S, 1)).1
    p.length = 9 ∧
    evalIntPoly p u ≤ evalIntPoly acc u -
      ((coef : ℝ) * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2)) * Real.exp (-(c * u)) := by
  intro S LS step p
  have hS_pos : 0 < S := certScale_pos
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hLS_pos : 0 < LS := by unfold LS certLogScale; norm_num
  have hLSR : (0 : ℝ) < (LS : ℝ) := Nat.cast_pos.mpr hLS_pos
  have hc0 : 0 ≤ c := (div_nonneg (Nat.cast_nonneg _) hLSR.le).trans hcLo
  have hstep_bd : ∀ (a : List Int) (pLo pHi f m : Nat), a.length = 9 → m < 7 → 0 < f →
      (pLo : ℝ) / (S : ℝ) ≤ c ^ m → c ^ m ≤ (pHi : ℝ) / (S : ℝ) →
      let res := step (a, pLo, pHi, f) m
      let f' := if m == 0 then 1 else f * m
      res.1.length = 9 ∧
      evalIntPoly res.1 u ≤ evalIntPoly a u -
        ((coef : ℝ) * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2)) * ((-c * u) ^ m / (f' : ℝ)) ∧
      (res.2.1 : ℝ) / (S : ℝ) ≤ c ^ (m + 1) ∧
      c ^ (m + 1) ≤ (res.2.2.1 : ℝ) / (S : ℝ) := by
    intro a pLo pHi f m ha hm hf hpL hpH
    have hf'_pos : 0 < (if m == 0 then 1 else f * m) := by
      cases m with
      | zero => simp
      | succ m' =>
        simp only [beq_iff_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact Nat.mul_pos hf (Nat.succ_pos m')
    set f' := if m == 0 then 1 else f * m
    set qHi : Int := if m % 2 == 0 then Int.ofNat (divCeil pHi f') else -(Int.ofNat (pLo / f'))
    have hqHi : (-c) ^ m / (f' : ℝ) ≤ (qHi : ℝ) / (S : ℝ) := by
      dsimp only [qHi]
      by_cases hev : m % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast]
        have hneg : (-c) ^ m = c ^ m := by
          obtain ⟨t, ht⟩ := Nat.even_iff.mpr hev; rw [ht, ← two_mul, pow_mul, pow_mul]; simp
        rw [hneg]
        calc c ^ m / (f' : ℝ) ≤ ((pHi : ℝ) / (S : ℝ)) / (f' : ℝ) := div_le_div_of_nonneg_right hpH (Nat.cast_nonneg _)
          _ = ((pHi : ℝ) / (f' : ℝ)) / (S : ℝ) := by ring
          _ ≤ ((divCeil pHi f' : Nat) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (real_div_le_divCeil pHi hf'_pos) hSR.le
      · have hodd : m % 2 = 1 := by omega
        have hbeq : (m % 2 == 0) = false := by simp [hodd]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_neg, Int.cast_natCast]
        have hneg : (-c) ^ m = -(c ^ m) := (Nat.odd_iff.mpr hodd).neg_pow c
        rw [hneg, neg_div, neg_div]
        refine neg_le_neg ?_
        calc ((pLo / f' : Nat) : ℝ) / (S : ℝ)
            ≤ ((pLo : ℝ) / (f' : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div pLo f') hSR.le
          _ = ((pLo : ℝ) / (S : ℝ)) / (f' : ℝ) := by ring
          _ ≤ c ^ m / (f' : ℝ) := div_le_div_of_nonneg_right hpL (Nat.cast_nonneg _)
    have hsub_le : ∀ Aj : Nat, ((iFloorDiv (-(Int.ofNat (Aj * coef) * qHi)) S : Int) : ℝ) ≤
        -((Aj : ℝ) * (coef : ℝ) * ((-c) ^ m / (f' : ℝ))) := fun Aj => by
      have h1 := iFloorDiv_le_real_div (-(Int.ofNat (Aj * coef) * qHi)) hS_pos
      have h2 : (((-(Int.ofNat (Aj * coef) * qHi) : Int) : ℝ)) / (S : ℝ) =
          -((Aj : ℝ) * (coef : ℝ) * ((qHi : ℝ) / (S : ℝ))) := by
        simp only [Int.cast_neg, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
        ring
      rw [h2] at h1
      exact h1.trans (neg_le_neg (mul_le_mul_of_nonneg_left hqHi (by positivity)))
    refine ⟨by simp [step, bernBExpNegStep, length_listSetAdd, ha], ?_, ?_, ?_⟩
    · dsimp only [step, bernBExpNegStep]
      rw [evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, length_listSetAdd, ha]; omega),
        evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, ha]; omega),
        evalIntPoly_listSetAdd _ (by rw [ha]; omega)]
      have h0 := mul_le_mul_of_nonneg_right (hsub_le A0) (pow_nonneg hu0 m)
      have h1 := mul_le_mul_of_nonneg_right (hsub_le A1) (pow_nonneg hu0 (m + 1))
      have h2 := mul_le_mul_of_nonneg_right (hsub_le A2) (pow_nonneg hu0 (m + 2))
      have hrhs_eq :
          (evalIntPoly a u - (A0 : ℝ) * (coef : ℝ) * ((-c) ^ m / (f' : ℝ)) * u ^ m) -
            (A1 : ℝ) * (coef : ℝ) * ((-c) ^ m / (f' : ℝ)) * u ^ (m + 1) -
            (A2 : ℝ) * (coef : ℝ) * ((-c) ^ m / (f' : ℝ)) * u ^ (m + 2) =
          evalIntPoly a u - (coef : ℝ) * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2) *
            ((-c * u) ^ m / (f' : ℝ)) := by
        rw [pow_succ u (m + 1), pow_succ u m, mul_pow]; ring
      rw [← hrhs_eq]
      have hlhs_le : evalIntPoly a u + (iFloorDiv (-(Int.ofNat (A0 * coef) * qHi)) S : ℝ) * u ^ m +
            (iFloorDiv (-(Int.ofNat (A1 * coef) * qHi)) S : ℝ) * u ^ (m + 1) +
            (iFloorDiv (-(Int.ofNat (A2 * coef) * qHi)) S : ℝ) * u ^ (m + 2) ≤
          evalIntPoly a u - (A0 : ℝ) * (coef : ℝ) * ((-c) ^ m / (f' : ℝ)) * u ^ m -
            (A1 : ℝ) * (coef : ℝ) * ((-c) ^ m / (f' : ℝ)) * u ^ (m + 1) -
            (A2 : ℝ) * (coef : ℝ) * ((-c) ^ m / (f' : ℝ)) * u ^ (m + 2) := by
        linarith [h0, h1, h2]
      exact hlhs_le
    · rw [pow_succ]
      calc (((pLo * cLo) / LS : Nat) : ℝ) / (S : ℝ)
          ≤ ((pLo * cLo : Nat) : ℝ) / (LS : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = ((pLo : ℝ) / (S : ℝ)) * ((cLo : ℝ) / (LS : ℝ)) := by push_cast; ring
        _ ≤ c ^ m * c := mul_le_mul hpL hcLo (by positivity) (pow_nonneg hc0 m)
    · rw [pow_succ]
      calc c ^ m * c ≤ ((pHi : ℝ) / (S : ℝ)) * ((cHi : ℝ) / (LS : ℝ)) := mul_le_mul hpH hcHi hc0 (by positivity)
        _ = ((pHi * cHi : Nat) : ℝ) / (LS : ℝ) / (S : ℝ) := by push_cast; ring
        _ ≤ ((divCeil (pHi * cHi) LS : Nat) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (real_div_le_divCeil _ hLS_pos) hSR.le
  dsimp only [p]; simp only [List.foldl_cons, List.foldl_nil]
  have h0 := hstep_bd acc S S 1 0 hlen (by norm_num) (by norm_num) (by rw [div_self hSR.ne']; simp) (by rw [div_self hSR.ne']; simp)
  have hex_step : ∀ (st : List Int × Nat × Nat × Nat) (m : Nat),
      st.1.length = 9 → m < 7 → 0 < st.2.2.2 →
      (st.2.1 : ℝ) / (S : ℝ) ≤ c ^ m → c ^ m ≤ (st.2.2.1 : ℝ) / (S : ℝ) →
      ∃ res : List Int × Nat × Nat × Nat,
        res = step st m ∧ res.1.length = 9 ∧
        res.2.2.2 = (if m == 0 then 1 else st.2.2.2 * m) ∧
        evalIntPoly res.1 u ≤ evalIntPoly st.1 u -
          ((coef : ℝ) * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2)) *
            ((-c * u) ^ m / ((if m == 0 then 1 else st.2.2.2 * m : Nat) : ℝ)) ∧
        (res.2.1 : ℝ) / (S : ℝ) ≤ c ^ (m + 1) ∧
        c ^ (m + 1) ≤ (res.2.2.1 : ℝ) / (S : ℝ) := fun st m ha hm hf hpL hpH => by
    have hh := hstep_bd st.1 st.2.1 st.2.2.1 st.2.2.2 m ha hm hf hpL hpH
    exact ⟨step (st.1, st.2.1, st.2.2.1, st.2.2.2) m, rfl, hh.1, rfl, hh.2.1, hh.2.2.1, hh.2.2.2⟩
  obtain ⟨s1, hs1_eq, hs1_l, hs1_f', hs1_e, hs1_lo, hs1_hi⟩ :=
    hex_step (acc, S, S, 1) 0 hlen (by decide) Nat.one_pos (by rw [div_self hSR.ne']; simp) (by rw [div_self hSR.ne']; simp)
  have hs1_f : s1.2.2.2 = 1 := by rw [hs1_f']; rfl
  obtain ⟨s2, hs2_eq, hs2_l, hs2_f', hs2_e, hs2_lo, hs2_hi⟩ :=
    hex_step s1 1 hs1_l (by decide) (by rw [hs1_f]; decide) hs1_lo hs1_hi
  have hs2_f : s2.2.2.2 = 1 := by rw [hs2_f', hs1_f]; rfl
  obtain ⟨s3, hs3_eq, hs3_l, hs3_f', hs3_e, hs3_lo, hs3_hi⟩ :=
    hex_step s2 2 hs2_l (by decide) (by rw [hs2_f]; decide) hs2_lo hs2_hi
  have hs3_f : s3.2.2.2 = 2 := by rw [hs3_f', hs2_f]; rfl
  obtain ⟨s4, hs4_eq, hs4_l, hs4_f', hs4_e, hs4_lo, hs4_hi⟩ :=
    hex_step s3 3 hs3_l (by decide) (by rw [hs3_f]; decide) hs3_lo hs3_hi
  have hs4_f : s4.2.2.2 = 6 := by rw [hs4_f', hs3_f]; rfl
  obtain ⟨s5, hs5_eq, hs5_l, hs5_f', hs5_e, hs5_lo, hs5_hi⟩ :=
    hex_step s4 4 hs4_l (by decide) (by rw [hs4_f]; decide) hs4_lo hs4_hi
  have hs5_f : s5.2.2.2 = 24 := by rw [hs5_f', hs4_f]; rfl
  obtain ⟨s6, hs6_eq, hs6_l, hs6_f', hs6_e, hs6_lo, hs6_hi⟩ :=
    hex_step s5 5 hs5_l (by decide) (by rw [hs5_f]; decide) hs5_lo hs5_hi
  have hs6_f : s6.2.2.2 = 120 := by rw [hs6_f', hs5_f]; rfl
  obtain ⟨s7, hs7_eq, hs7_l, _, hs7_e, _, _⟩ :=
    hex_step s6 6 hs6_l (by decide) (by rw [hs6_f]; decide) hs6_lo hs6_hi
  rw [← hs1_eq, ← hs2_eq, ← hs3_eq, ← hs4_eq, ← hs5_eq, ← hs6_eq, ← hs7_eq]
  refine ⟨hs7_l, ?_⟩
  have ht := exp_neg_le_taylor6 (mul_nonneg hc0 hu0)
  let K : ℝ := (coef : ℝ) * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2)
  have hfac_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hmul := mul_le_mul_of_nonneg_left ht hfac_nn
  have h0'' : evalIntPoly s1.1 u ≤ evalIntPoly acc u - K :=
    hs1_e.trans_eq (by dsimp only [K]; simp only [beq_self_eq_true, ite_true, pow_zero, Nat.cast_one, div_one, mul_one])
  have h1'' : evalIntPoly s2.1 u ≤ evalIntPoly s1.1 u + K * (c * u) :=
    hs2_e.trans_eq (by dsimp only [K]; simp only [hs1_f, show (1 == 0) = false by decide, Bool.false_eq_true, ite_false, pow_one, mul_one, Nat.cast_one, div_one]; ring)
  have h2'' : evalIntPoly s3.1 u ≤ evalIntPoly s2.1 u - K * ((c * u) ^ 2 / 2) :=
    hs3_e.trans_eq (by dsimp only [K]; simp only [hs2_f, show (2 == 0) = false by decide, Bool.false_eq_true, ite_false]; push_cast; ring)
  have h3'' : evalIntPoly s4.1 u ≤ evalIntPoly s3.1 u + K * ((c * u) ^ 3 / 6) :=
    hs4_e.trans_eq (by dsimp only [K]; simp only [hs3_f, show (3 == 0) = false by decide, Bool.false_eq_true, ite_false]; push_cast; ring)
  have h4'' : evalIntPoly s5.1 u ≤ evalIntPoly s4.1 u - K * ((c * u) ^ 4 / 24) :=
    hs5_e.trans_eq (by dsimp only [K]; simp only [hs4_f, show (4 == 0) = false by decide, Bool.false_eq_true, ite_false]; push_cast; ring)
  have h5'' : evalIntPoly s6.1 u ≤ evalIntPoly s5.1 u + K * ((c * u) ^ 5 / 120) :=
    hs6_e.trans_eq (by dsimp only [K]; simp only [hs5_f, show (5 == 0) = false by decide, Bool.false_eq_true, ite_false]; push_cast; ring)
  have h6'' : evalIntPoly s7.1 u ≤ evalIntPoly s6.1 u - K * ((c * u) ^ 6 / 720) :=
    hs7_e.trans_eq (by dsimp only [K]; simp only [hs6_f, show (6 == 0) = false by decide, Bool.false_eq_true, ite_false]; push_cast; ring)
  have hchain_real : ∀ (e0 e1 e2 e3 e4 e5 e6 e7 K' cu : ℝ),
      e1 ≤ e0 - K' → e2 ≤ e1 + K' * cu → e3 ≤ e2 - K' * (cu ^ 2 / 2) →
      e4 ≤ e3 + K' * (cu ^ 3 / 6) → e5 ≤ e4 - K' * (cu ^ 4 / 24) →
      e6 ≤ e5 + K' * (cu ^ 5 / 120) → e7 ≤ e6 - K' * (cu ^ 6 / 720) →
      e7 ≤ e0 - K' * (1 - cu + cu ^ 2 / 2 - cu ^ 3 / 6 + cu ^ 4 / 24 - cu ^ 5 / 120 + cu ^ 6 / 720) := by
    intro e0 e1 e2 e3 e4 e5 e6 e7 K' cu a0 a1 a2 a3 a4 a5 a6; linarith
  have hchain : evalIntPoly s7.1 u ≤
      evalIntPoly acc u - K * (1 - c * u + (c * u) ^ 2 / 2 - (c * u) ^ 3 / 6 + (c * u) ^ 4 / 24 - (c * u) ^ 5 / 120 + (c * u) ^ 6 / 720) :=
    hchain_real _ _ _ _ _ _ _ _ K (c * u) h0'' h1'' h2'' h3'' h4'' h5'' h6''
  exact hchain.trans (sub_le_sub_left hmul _)

lemma certBlocksB_RU1Lo_pos :
    ∀ b ∈ certBlocksB,
      0 < (powBounds certScale ((certRNum * certScale) / certRDen)
            (divCeil (certRNum * certScale) certRDen) (b.2 + 1)).1 := by
  have h : (certBlocksB.all fun b =>
      decide (0 < (powBounds certScale ((certRNum * certScale) / certRDen)
        (divCeil (certRNum * certScale) certRDen) (b.2 + 1)).1)) = true := by decide +kernel
  intro b hb
  exact of_decide_eq_true ((List.all_eq_true.mp h) b hb)

lemma certBlocksB_ge_cut : ∀ b ∈ certBlocksB, certKCut ≤ b.1 := by
  have h : (certBlocksB.all fun b => decide (certKCut ≤ b.1)) = true := by decide +kernel
  intro b hb
  exact of_decide_eq_true ((List.all_eq_true.mp h) b hb)

private lemma evalIntPoly_pair9 (a b : Int) (u : ℝ) :
    evalIntPoly [a, b, 0, 0, 0, 0, 0, 0, 0] u = (a : ℝ) + (b : ℝ) * u := by
  unfold evalIntPoly
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
    listGetInt, List.drop_zero, List.drop_succ_cons, List.headD_cons,
    Int.cast_zero, zero_mul, add_zero, zero_add, pow_zero, mul_one, pow_one]

private lemma bernBlockB_sub3_sound (acc : List Int) (A0 A1 A2 coef : Nat) (u sumR term : ℝ)
    (hl : acc.length = 9) (hev : evalIntPoly acc u ≤ sumR)
    (hbound : term ≤ (coef : ℝ) * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2)) :
    let res := listSetAdd (listSetAdd (listSetAdd acc 0 (-(Int.ofNat (A0 * coef))))
      1 (-(Int.ofNat (A1 * coef)))) 2 (-(Int.ofNat (A2 * coef)))
    res.length = 9 ∧ evalIntPoly res u ≤ sumR - term := by
  refine ⟨by simp [length_listSetAdd, hl], ?_⟩
  rw [evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, length_listSetAdd, hl]; norm_num),
    evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, hl]; norm_num),
    evalIntPoly_listSetAdd _ (by rw [hl]; norm_num)]
  simp only [Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast, pow_zero, mul_one, pow_one]
  have hsub_ge : term ≤ ((A0 * coef : Nat) : ℝ) + ((A1 * coef : Nat) : ℝ) * u + ((A2 * coef : Nat) : ℝ) * u ^ 2 := by
    calc term ≤ (coef : ℝ) * ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2) := hbound
      _ = _ := by push_cast; ring
  calc evalIntPoly acc u + -((A0 * coef : Nat) : ℝ) + -((A1 * coef : Nat) : ℝ) * u + -((A2 * coef : Nat) : ℝ) * u ^ 2
      = evalIntPoly acc u - (((A0 * coef : Nat) : ℝ) + ((A1 * coef : Nat) : ℝ) * u + ((A2 * coef : Nat) : ℝ) * u ^ 2) := by ring
    _ ≤ sumR - term := sub_le_sub hev hsub_ge

private lemma bernBlockB_beta_le (r : RadAtom) (hr_mem : r ∈ certRadAtoms) :
    betaTheta certC ((r.tNum : ℝ) / (r.tDen : ℝ)) ≤ (r.bHi : ℝ) / (certScale : ℝ) := by
  have hprop := certRadAtoms_valid_props r hr_mem
  have htDR : (0 : ℝ) < (r.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  by_cases hqeq : r.tNum * certQDen = certQNum * r.tDen
  · have h1 := hprop.2.2.2.1 hqeq
    have ht_q : (r.tNum : ℝ) / (r.tDen : ℝ) = certC ^ 2 := by
      have hqDR : (0 : ℝ) < (certQDen : ℝ) := Nat.cast_pos.mpr certQDen_pos'
      rw [show certC ^ 2 = (certQNum : ℝ) / (certQDen : ℝ) from certQ_eq]
      rw [div_eq_div_iff htDR.ne' hqDR.ne']; exact_mod_cast hqeq
    rw [ht_q]; unfold betaTheta sigmaTheta
    have hc0 : 0 < certC := certGlobalGeom_sound.1
    rw [div_self (pow_ne_zero 2 hc0.ne'), show certC ^ 2 = certQ from rfl, phiInf_one' certQ_pos.le certQ_lt_one]
    norm_num; exact (one_le_div hSR).mpr h1
  · exact hprop.2.2.2.2.1 hqeq

private lemma bernBlockB_rad_term_base {k : Nat} (r : RadAtom) (hr_mem : r ∈ certRadAtoms) :
    ((certGammaDen * certRDen * certWScale * certScaleB * certScale : Nat) : ℝ) *
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        (((r.W : ℝ) / (certWScale : ℝ)) * betaTheta certC ((r.tNum : ℝ) / (r.tDen : ℝ)) *
          ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k / certR ^ (k + 1)) ≤
      ((certGammaDen * certRDen * divCeil (r.W * r.bHi * certRDen) certRNum * certScaleB : Nat) : ℝ) *
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k := by
  set wbHi := divCeil (r.W * r.bHi * certRDen) certRNum
  set SC : Nat := certGammaDen * certRDen * certWScale * certScaleB * certScale
  set t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
  have hSR : (0 : ℝ) < (certScale : ℝ) := Nat.cast_pos.mpr certScale_pos
  have hWSR : (0 : ℝ) < (certWScale : ℝ) := Nat.cast_pos.mpr certWScale_pos
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos'
  have hRN0 : 0 < certRNum := certRNum_pos'
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  have hbeta_le : betaTheta certC t ≤ (r.bHi : ℝ) / (certScale : ℝ) := bernBlockB_beta_le r hr_mem
  have hwb_ge : ((r.W : ℝ) / (certWScale : ℝ)) * ((r.bHi : ℝ) / (certScale : ℝ)) / certR ≤
      (wbHi : ℝ) / ((certWScale * certScale : Nat) : ℝ) := by
    calc ((r.W : ℝ) / (certWScale : ℝ)) * ((r.bHi : ℝ) / (certScale : ℝ)) / certR
        = ((r.W * r.bHi * certRDen : Nat) : ℝ) / (certRNum : ℝ) / ((certWScale * certScale : Nat) : ℝ) := by
            change ((r.W : ℝ) / (certWScale : ℝ)) * ((r.bHi : ℝ) / (certScale : ℝ)) / ((certRNum : ℝ) / (certRDen : ℝ)) = _
            push_cast; field_simp [hWSR.ne', hSR.ne', hRDR.ne', Nat.cast_ne_zero.mpr hRN0.ne']
      _ ≤ (wbHi : ℝ) / ((certWScale * certScale : Nat) : ℝ) :=
          div_le_div_of_nonneg_right (real_div_le_divCeil _ hRN0) (by positivity)
  have h1 : ((r.W : ℝ) / (certWScale : ℝ)) * betaTheta certC t / certR ≤
      (wbHi : ℝ) / ((certWScale * certScale : Nat) : ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbeta_le (by positivity)) hR0.le).trans hwb_ge
  have h2 : (SC : ℝ) * ((wbHi : ℝ) / ((certWScale * certScale : Nat) : ℝ)) =
      ((certGammaDen * certRDen * wbHi * certScaleB : Nat) : ℝ) := by
    dsimp only [SC]; push_cast; field_simp [hWSR.ne', hSR.ne']
  rw [pow_succ' certR k, show ((r.W : ℝ) / (certWScale : ℝ)) * betaTheta certC t * t ^ k / (certR * certR ^ k) =
    (((r.W : ℝ) / (certWScale : ℝ)) * betaTheta certC t / certR) * (t / certR) ^ k by rw [div_pow]; ring]
  calc (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        ((((r.W : ℝ) / (certWScale : ℝ)) * betaTheta certC t / certR) * (t / certR) ^ k)
      ≤ (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        (((wbHi : ℝ) / ((certWScale * certScale : Nat) : ℝ)) * (t / certR) ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
    _ = _ := by rw [← h2]; ring

private lemma bernBlockB_rad_coef_ge {L : Nat} (hL_lt : L < 2 ^ 24) (r : RadAtom) (hr_mem : r ∈ certRadAtoms) :
    ((certGammaDen * certRDen * divCeil (r.W * r.bHi * certRDen) certRNum * certScaleB : Nat) : ℝ) *
        (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ L ≤
      ((certGammaDen * certRDen * divCeil (r.W * r.bHi * certRDen) certRNum *
        (powBounds certScaleB ((r.tNum * certRDen * certScaleB) / (r.tDen * certRNum))
          (divCeil (r.tNum * certRDen * certScaleB) (r.tDen * certRNum)) L).2 : Nat) : ℝ) := by
  set wbHi := divCeil (r.W * r.bHi * certRDen) certRNum
  set rn := r.tNum * certRDen
  set rd := r.tDen * certRNum
  set rHiB := (powBounds certScaleB ((rn * certScaleB) / rd) (divCeil (rn * certScaleB) rd) L).2
  set t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
  have hprop := certRadAtoms_valid_props r hr_mem
  have htDR : (0 : ℝ) < (r.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
  have hSB_pos : 0 < certScaleB := by unfold certScaleB; norm_num
  have hSBR : (0 : ℝ) < (certScaleB : ℝ) := Nat.cast_pos.mpr hSB_pos
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos'
  have hRN0 : 0 < certRNum := certRNum_pos'
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  have hratio_eq : t / certR = ((rn * certScaleB : Nat) : ℝ) / (rd : ℝ) / (certScaleB : ℝ) := by
    change ((r.tNum : ℝ) / (r.tDen : ℝ)) / ((certRNum : ℝ) / (certRDen : ℝ)) = _
    dsimp only [rn, rd]; push_cast
    field_simp [hSBR.ne', htDR.ne', hRDR.ne', Nat.cast_ne_zero.mpr hRN0.ne']
  have hpb := (powBounds_sound (n := L) hSB_pos hL_lt (div_nonneg (div_nonneg (Nat.cast_nonneg _) htDR.le) hR0.le)
    (by
      rw [hratio_eq]
      exact div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSBR.le)
    (by
      rw [hratio_eq]
      exact div_le_div_of_nonneg_right (real_div_le_divCeil _ (Nat.mul_pos hprop.1 hRN0)) hSBR.le)).2
  push_cast
  have hmul := mul_le_mul_of_nonneg_left hpb
    (by positivity : (0 : ℝ) ≤ (certGammaDen : ℝ) * (certRDen : ℝ) * (wbHi : ℝ) * (certScaleB : ℝ))
  calc (certGammaDen : ℝ) * (certRDen : ℝ) * (wbHi : ℝ) * (certScaleB : ℝ) * (t / certR) ^ L
      ≤ (certGammaDen : ℝ) * (certRDen : ℝ) * (wbHi : ℝ) * (certScaleB : ℝ) * ((rHiB : ℝ) / (certScaleB : ℝ)) := hmul
    _ = _ := by field_simp [hSBR.ne']

private lemma bernBlockB_rad_step_sound {L span k A0 A1 A2 : Nat} {u : ℝ}
    (hL_lt : L < 2 ^ 24) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hk_eq : (k : ℝ) = (L : ℝ) + (span : ℝ) * u) (hLk : L ≤ k)
    (hA_eq : (A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2))
    (r : RadAtom) (hr_mem : r ∈ certRadAtoms) (acc : List Int) (sumR : ℝ)
    (hl : acc.length = 9) (hev : evalIntPoly acc u ≤ sumR) :
    let SC : Nat := certGammaDen * certRDen * certWScale * certScaleB * certScale
    let t : ℝ := (r.tNum : ℝ) / (r.tDen : ℝ)
    let res := bernBRadStep L span A0 A1 A2 acc r
    res.length = 9 ∧
    evalIntPoly res u ≤ sumR - (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
      (((r.W : ℝ) / (certWScale : ℝ)) * betaTheta certC t * t ^ k / certR ^ (k + 1)) := by
  intro SC t res
  have hprop := certRadAtoms_valid_props r hr_mem
  have htDR : (0 : ℝ) < (r.tDen : ℝ) := Nat.cast_pos.mpr hprop.1
  have hRDR : (0 : ℝ) < (certRDen : ℝ) := Nat.cast_pos.mpr certRDen_pos'
  have hRN0 : 0 < certRNum := certRNum_pos'
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  have hterm_base := bernBlockB_rad_term_base (k := k) r hr_mem
  dsimp only [res, bernBRadStep]
  by_cases hReq : r.tNum * certRDen = certRNum * r.tDen
  · simp only [hReq, beq_self_eq_true, ↓reduceIte]
    have htR1 : t / certR = 1 := by
      change ((r.tNum : ℝ) / (r.tDen : ℝ)) / ((certRNum : ℝ) / (certRDen : ℝ)) = 1
      rw [div_eq_one_iff_eq (div_ne_zero (Nat.cast_ne_zero.mpr hRN0.ne') hRDR.ne'),
        div_eq_div_iff htDR.ne' hRDR.ne']; exact_mod_cast hReq
    change (t / certR = 1) at htR1
    rw [show ((r.tNum : ℝ) / (r.tDen : ℝ)) / certR = 1 from htR1, one_pow, mul_one] at hterm_base
    simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]
    refine bernBlockB_sub3_sound acc A0 A1 A2 _ u sumR _ hl hev ?_
    exact hterm_base.trans_eq (by rw [hA_eq])
  · have hbeq : (r.tNum * certRDen == certRNum * r.tDen) = false := beq_false_of_ne hReq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hcoef_ge := bernBlockB_rad_coef_ge hL_lt r hr_mem
    by_cases hfast : 2 * (r.tNum * certRDen) < r.tDen * certRNum
    · simp only [hfast, ↓reduceIte]
      have htk_le : (t / certR) ^ k ≤ (t / certR) ^ L :=
        pow_le_pow_of_le_one (by positivity) ((div_le_one hR0).mpr hprop.2.2.1) hLk
      refine bernBlockB_sub3_sound acc A0 A1 A2 _ u sumR _ hl hev ?_
      rw [hA_eq]
      calc _ ≤ _ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (t / certR) ^ k := hterm_base
        _ ≤ _ * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (t / certR) ^ L :=
            mul_le_mul_of_nonneg_left htk_le (by positivity)
        _ = (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (_ * (t / certR) ^ L) := by ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hcoef_ge (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2))
            linarith
    · simp only [hfast, ↓reduceIte]
      have hlog_lo := hprop.2.2.2.2.2.2.1
      have hlog_hi := hprop.2.2.2.2.2.2.2
      have hratio_pos : 0 < t / certR := lt_of_lt_of_le (Real.exp_pos _) hlog_lo
      have hnl_lo : -Real.log (t / certR) ≤ (r.nlHi : ℝ) / (certLogScale : ℝ) := by
        have := Real.log_le_log (Real.exp_pos _) hlog_lo
        rw [Real.log_exp] at this; change _ ≤ Real.log (t / certR) at this; linarith
      have hnl_hi : (r.nlLo : ℝ) / (certLogScale : ℝ) ≤ -Real.log (t / certR) := by
        have := Real.log_le_log hratio_pos hlog_hi
        rw [Real.log_exp] at this; change Real.log (t / certR) ≤ _ at this; linarith
      have hstep := foldl_bernB_expNeg_sound A0 A1 A2
        (certGammaDen * certRDen * divCeil (r.W * r.bHi * certRDen) certRNum *
          (powBounds certScaleB ((r.tNum * certRDen * certScaleB) / (r.tDen * certRNum))
            (divCeil (r.tNum * certRDen * certScaleB) (r.tDen * certRNum)) L).2)
        (span * r.nlLo) (span * r.nlHi)
        ((span : ℝ) * (-Real.log (t / certR)))
        (by push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnl_hi (Nat.cast_nonneg _))
        (by push_cast; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnl_lo (Nat.cast_nonneg _))
        hu0 hu1 acc hl
      have hpow_eq : (t / certR) ^ k = (t / certR) ^ L *
          Real.exp (-(((span : ℝ) * (-Real.log (t / certR))) * u)) := by
        rw [show (t / certR) ^ k = Real.exp ((k : ℝ) * Real.log (t / certR)) by
            rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos, Real.rpow_natCast],
          show (t / certR) ^ L = Real.exp ((L : ℝ) * Real.log (t / certR)) by
            rw [mul_comm, Real.exp_mul, Real.exp_log hratio_pos, Real.rpow_natCast],
          ← Real.exp_add, hk_eq]; congr 1; ring
      have hterm_exp : (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            (((r.W : ℝ) / (certWScale : ℝ)) * betaTheta certC t * t ^ k / certR ^ (k + 1)) ≤
          ((certGammaDen * certRDen * divCeil (r.W * r.bHi * certRDen) certRNum *
              (powBounds certScaleB ((r.tNum * certRDen * certScaleB) / (r.tDen * certRNum))
                (divCeil (r.tNum * certRDen * certScaleB) (r.tDen * certRNum)) L).2 : Nat) : ℝ) *
            ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2) *
            Real.exp (-(((span : ℝ) * (-Real.log (t / certR))) * u)) := by
        rw [hA_eq]
        calc _ ≤ ((certGammaDen * certRDen * divCeil (r.W * r.bHi * certRDen) certRNum * certScaleB : Nat) : ℝ) *
              (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ k := hterm_base
          _ = (((certGammaDen * certRDen * divCeil (r.W * r.bHi * certRDen) certRNum * certScaleB : Nat) : ℝ) *
                (((r.tNum : ℝ) / (r.tDen : ℝ)) / certR) ^ L) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
                Real.exp (-(((span : ℝ) * (-Real.log (t / certR))) * u)) := by
                change _ = (_ * (t / certR) ^ L) * _ * _
                rw [hpow_eq]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef_ge (by positivity)) (Real.exp_pos _).le
      exact ⟨hstep.1, hstep.2.trans (sub_le_sub hev hterm_exp)⟩

private lemma bernBlockB_rad_fold_sound {L span k A0 A1 A2 : Nat} {u : ℝ}
    (hL_lt : L < 2 ^ 24) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hk_eq : (k : ℝ) = (L : ℝ) + (span : ℝ) * u) (hLk : L ≤ k)
    (hA_eq : (A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2))
    (rs : List RadAtom) (acc : List Int) (sumR : ℝ)
    (hmem : ∀ r ∈ rs, r ∈ certRadAtoms) (hl : acc.length = 9) (hev : evalIntPoly acc u ≤ sumR) :
    let SC : Nat := certGammaDen * certRDen * certWScale * certScaleB * certScale
    let pFinal := rs.foldl (bernBRadStep L span A0 A1 A2) acc
    pFinal.length = 9 ∧
    evalIntPoly pFinal u ≤ sumR - (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
      ((rs.map fun r => ((r.W : ℝ) / (certWScale : ℝ)) *
        betaTheta certC ((r.tNum : ℝ) / (r.tDen : ℝ)) *
        ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k).sum / certR ^ (k + 1)) := by
  induction rs generalizing acc sumR with
  | nil => simpa using And.intro hl hev
  | cons r rest ih =>
    have hstep := bernBlockB_rad_step_sound hL_lt hu0 hu1 hk_eq hLk hA_eq
      r (hmem r List.mem_cons_self) acc sumR hl hev
    dsimp only
    rw [List.foldl_cons, List.map_cons, List.sum_cons, add_div, mul_add]
    have hrec := ih (bernBRadStep L span A0 A1 A2 acc r) _
      (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hstep.1 hstep.2
    exact ⟨hrec.1, hrec.2.trans (le_of_eq (by ring))⟩

lemma bernBlockB_sound {L U : Nat} (hok : checkBernBlockB (L, U) = true)
    (hL_cut : certKCut ≤ L) (hU_lt : U + 1 < 2 ^ 24)
    (hRU1_pos : 0 < (powBounds certScale ((certRNum * certScale) / certRDen)
      (divCeil (certRNum * certScale) certRDen) (U + 1)).1)
    {k : Nat} (hLk : L ≤ k) (hkU : k ≤ U) :
    (∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) +
      certC68a.nuHat k ≤ certC68a.JLower k + certC68a.tau k := by
  have hUL : ¬ U < L := by omega
  rw [checkBernBlockB] at hok
  dsimp only at hok
  rw [ite_eq_right hUL, List.all_eq_true] at hok
  set span := U - L
  set S := certScale; set SB := certScaleB; set LS := certLogScale
  set GD := certGammaDen; set GN := certGammaNum; set RD := certRDen; set RN := certRNum; set WS := certWScale
  set SC : Nat := GD * RD * WS * SB * S
  have hS_pos : 0 < S := certScale_pos
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hSB_pos : 0 < SB := by unfold SB certScaleB; norm_num
  have hSBR : (0 : ℝ) < (SB : ℝ) := Nat.cast_pos.mpr hSB_pos
  have hWSR : (0 : ℝ) < (WS : ℝ) := Nat.cast_pos.mpr certWScale_pos
  have hVR : (0 : ℝ) < (certVScale : ℝ) := Nat.cast_pos.mpr certVScale_pos
  have hLSR : (0 : ℝ) < (LS : ℝ) := by unfold LS certLogScale; norm_num
  have hgDR : (0 : ℝ) < (GD : ℝ) := Nat.cast_pos.mpr certGammaDen_pos'
  have hRDR : (0 : ℝ) < (RD : ℝ) := Nat.cast_pos.mpr certRDen_pos'
  have hRN0 : 0 < RN := certRNum_pos'
  have hRN_lt : RN < RD := certRNum_lt_RDen'
  have hR0 : 0 < certR := certQ_pos.trans certGlobalGeom_sound.2.2.1
  have hR1 : certR < 1 := certGlobalGeom_sound.2.2.2.1
  have hSCR : (0 : ℝ) < (SC : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos certGammaDen_pos' certRDen_pos') certWScale_pos) hSB_pos) hS_pos)
  set u : ℝ := if span = 0 then 0 else ((k - L : Nat) : ℝ) / (span : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; split_ifs <;> positivity
  have hu1 : u ≤ 1 := by
    dsimp only [u]; split_ifs with h0
    · norm_num
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]; exact_mod_cast (by omega : k - L ≤ span)
  have hk_eq : (k : ℝ) = (L : ℝ) + (span : ℝ) * u := by
    dsimp only [u]; split_ifs with h0
    · have : k = L := by omega
      rw [this]; simp
    · have hsp : (span : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      field_simp [hsp]; exact_mod_cast (show k = L + (k - L) by omega)
  set A0 := (L + 1) * (L + 2); set A1 := (2 * L + 3) * span; set A2 := span * span
  have hA_eq : (A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2 = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
    dsimp only [A0, A1, A2]; rw [hk_eq]; push_cast; ring
  -- p0
  set p0 : List Int := [
    Int.ofNat ((L + 2) * GD * RD * WS * SB * S) - Int.ofNat (GN * (RD * WS * SB * S) + GN * (L + 1) * (RD - RN) * WS * SB * S),
    Int.ofNat (span * GD * RD * WS * SB * S) - Int.ofNat (GN * span * (RD - RN) * WS * SB * S),
    0, 0, 0, 0, 0, 0, 0]
  have hp0_ev : evalIntPoly p0 u =
      (SC : ℝ) * (((k : ℝ) + 2) - certC68a.γR * (1 + ((k : ℝ) + 1) * (1 - certR))) := by
    have halg : ∀ (l sp gD gN rD rN wS sB sc : ℝ), gD ≠ 0 → rD ≠ 0 →
        (((l + 2) * gD * rD * wS * sB * sc) -
          (gN * (rD * wS * sB * sc) + gN * (l + 1) * (rD - rN) * wS * sB * sc)) +
        ((sp * gD * rD * wS * sB * sc) - (gN * sp * (rD - rN) * wS * sB * sc)) * u =
        (gD * rD * wS * sB * sc) *
          (((l + sp * u) + 2) - (gN / gD) * (1 + ((l + sp * u) + 1) * (1 - rN / rD))) := by
      intro l sp gD gN rD rN wS sB sc hg hR; field_simp [hg, hR]; ring
    dsimp only [p0]
    rw [evalIntPoly_pair9]
    change _ = (SC : ℝ) * (((k : ℝ) + 2) - ((GN : ℝ) / (GD : ℝ)) * (1 + ((k : ℝ) + 1) * (1 - (RN : ℝ) / (RD : ℝ))))
    have hcast : ∀ n : Nat, ((Int.ofNat n : Int) : ℝ) = (n : ℝ) := fun n => by simp
    dsimp only [SC]; rw [hk_eq]
    rw [Int.cast_sub, Int.cast_sub, hcast, hcast, hcast, hcast]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_sub hRN_lt.le]
    exact halg (L : ℝ) (span : ℝ) (GD : ℝ) (GN : ℝ) (RD : ℝ) (RN : ℝ) (WS : ℝ) (SB : ℝ) (S : ℝ) hgDR.ne' hRDR.ne'
  -- p1 (+ gR * R^{-(L+1)} * exp(cR * u))
  have hR_pb_L1 := (powBounds_sound (n := L + 1) hS_pos (by omega : L + 1 < 2 ^ 24) hR0.le
    (by
      calc (((RN * S) / RD : Nat) : ℝ) / (S : ℝ)
          ≤ ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = certR := by
            change ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ) = (RN : ℝ) / (RD : ℝ)
            push_cast; field_simp [hSR.ne', hRDR.ne'])
    (by
      calc certR = ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ) := by
            change (RN : ℝ) / (RD : ℝ) = ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ)
            push_cast; field_simp [hSR.ne', hRDR.ne']
        _ ≤ ((divCeil (RN * S) RD : Nat) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (real_div_le_divCeil _ (by exact_mod_cast hRDR)) hSR.le)).2
  set RL1Hi := (powBounds S ((RN * S) / RD) (divCeil (RN * S) RD) (L + 1)).2
  have hRL1Hi_pos : 0 < RL1Hi := by
    have : (0 : ℝ) < (RL1Hi : ℝ) / (S : ℝ) := (pow_pos hR0 (L + 1)).trans_le hR_pb_L1
    by_contra h0; push Not at h0
    have hzero : RL1Hi = 0 := Nat.eq_zero_of_le_zero h0
    rw [hzero] at this; simp at this
  have hinvRL1 : (((S * S) / RL1Hi : Nat) : ℝ) / (S : ℝ) ≤ certR⁻¹ ^ (L + 1) := by
    calc (((S * S) / RL1Hi : Nat) : ℝ) / (S : ℝ)
        ≤ ((S * S : Nat) : ℝ) / (RL1Hi : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
      _ = ((RL1Hi : ℝ) / (S : ℝ))⁻¹ := by push_cast; field_simp [hSR.ne', Nat.cast_ne_zero.mpr hRL1Hi_pos.ne']
      _ ≤ (certR ^ (L + 1))⁻¹ := inv_anti₀ (pow_pos hR0 (L + 1)) hR_pb_L1
      _ = certR⁻¹ ^ (L + 1) := (inv_pow certR (L + 1)).symm
  have hcR_le : ((span * certRNlogLo : Nat) : ℝ) / (LS : ℝ) ≤ (span : ℝ) * (-Real.log certR) := by
    have hlog := Real.log_le_log hR0 certRNlog_sound.2.2
    rw [Real.log_exp] at hlog
    push_cast; rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hp1_res := foldl_bernB_expPos_sound L span ((S * S) / RL1Hi) (span * certRNlogLo) hinvRL1 hcR_le hu0 hu1 p0 rfl
  set p1 := ([0, 1, 2, 3, 4, 5, 6, 7, 8].foldl (bernBExpPosStep ((S * S) / RL1Hi) (span * certRNlogLo)) (p0, S, 1)).1
  have hR_pow_eq : certR⁻¹ ^ (L + 1) * Real.exp (((span : ℝ) * (-Real.log certR)) * u) = certR⁻¹ ^ (k + 1) := by
    rw [show certR⁻¹ ^ (L + 1) = Real.exp (-(((L : ℝ) + 1) * Real.log certR)) by
        rw [inv_pow, show ((L : ℝ) + 1) * Real.log certR = Real.log certR * ((L + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.exp_neg, Real.exp_mul, Real.exp_log hR0, Real.rpow_natCast],
      ← Real.exp_add,
      show -(((L : ℝ) + 1) * Real.log certR) + ((span : ℝ) * (-Real.log certR)) * u = -(Real.log certR * ((k + 1 : ℕ) : ℝ)) by
        push_cast; rw [hk_eq]; ring,
      Real.exp_neg, Real.exp_mul, Real.exp_log hR0, Real.rpow_natCast, inv_pow]
  -- p2 (- (k+1)(k+2) * (nu_cut / R^{U+1}))
  have hR_pb_U1 := (powBounds_sound (n := U + 1) hS_pos hU_lt hR0.le
    (by
      calc (((RN * S) / RD : Nat) : ℝ) / (S : ℝ)
          ≤ ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (nat_div_le_real_div _ _) hSR.le
        _ = certR := by
            change ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ) = (RN : ℝ) / (RD : ℝ)
            push_cast; field_simp [hSR.ne', hRDR.ne'])
    (by
      calc certR = ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ) := by
            change (RN : ℝ) / (RD : ℝ) = ((RN * S : Nat) : ℝ) / (RD : ℝ) / (S : ℝ)
            push_cast; field_simp [hSR.ne', hRDR.ne']
        _ ≤ ((divCeil (RN * S) RD : Nat) : ℝ) / (S : ℝ) := div_le_div_of_nonneg_right (real_div_le_divCeil _ (by exact_mod_cast hRDR)) hSR.le)).1
  set RU1Lo := (powBounds S ((RN * S) / RD) (divCeil (RN * S) RD) (U + 1)).1
  set nuUb := divCeil (certNuCutHi * S) RU1Lo
  set nuSc := divCeil (GD * RD * nuUb * SB) certVRatio
  set p2 := listSetAdd (listSetAdd (listSetAdd p1 0 (-(Int.ofNat (A0 * nuSc))))
    1 (-(Int.ofNat (A1 * nuSc)))) 2 (-(Int.ofNat (A2 * nuSc)))
  have hnu_term : (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (certC68a.nuHat k / certR ^ (k + 1)) ≤
      ((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2) * (nuSc : ℝ) := by
    have hnu_k := certNuCutHi_sound (hL_cut.trans hLk)
    have hqk_R : certQ ^ (k - certKCut) / certR ^ (k + 1) ≤ (certR ^ (U + 1))⁻¹ := by
      have h1 : certQ ^ (k - certKCut) ≤ 1 := pow_le_one₀ certQ_pos.le certQ_lt_one.le
      have h2 : certR ^ (U + 1) ≤ certR ^ (k + 1) := pow_le_pow_of_le_one hR0.le hR1.le (by omega)
      calc certQ ^ (k - certKCut) / certR ^ (k + 1)
          ≤ 1 / certR ^ (k + 1) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ 1 / certR ^ (U + 1) := div_le_div_of_nonneg_left zero_le_one (pow_pos hR0 _) h2
        _ = (certR ^ (U + 1))⁻¹ := one_div _
    have hnuUb_ge : ((certNuCutHi : ℝ) / ((certVScale * S : Nat) : ℝ)) / certR ^ (U + 1) ≤
        (nuUb : ℝ) / ((certVScale * S : Nat) : ℝ) := by
      have hstep : (certNuCutHi : ℝ) / certR ^ (U + 1) ≤ (nuUb : ℝ) := by
        calc (certNuCutHi : ℝ) / certR ^ (U + 1)
            ≤ (certNuCutHi : ℝ) / ((RU1Lo : ℝ) / (S : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hR_pb_U1
          _ = ((certNuCutHi * S : Nat) : ℝ) / (RU1Lo : ℝ) := by push_cast; field_simp [hSR.ne']
          _ ≤ (nuUb : ℝ) := real_div_le_divCeil _ hRU1_pos
      calc ((certNuCutHi : ℝ) / ((certVScale * S : Nat) : ℝ)) / certR ^ (U + 1)
          = ((certNuCutHi : ℝ) / certR ^ (U + 1)) / ((certVScale * S : Nat) : ℝ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hstep (by positivity)
    have hnuSc_ge : (SC : ℝ) * ((nuUb : ℝ) / ((certVScale * S : Nat) : ℝ)) ≤ (nuSc : ℝ) := by
      have hvr_pos : 0 < certVRatio := by unfold certVRatio; norm_num
      calc (SC : ℝ) * ((nuUb : ℝ) / ((certVScale * S : Nat) : ℝ))
          = ((GD * RD * nuUb * SB : Nat) : ℝ) / (certVRatio : ℝ) := by
            dsimp only [SC, WS, S]; rw [certVRatio_eq]; push_cast
            field_simp [hVR.ne', (Nat.cast_pos.mpr certWScale_pos).ne', (Nat.cast_pos.mpr certScale_pos).ne']
        _ ≤ (nuSc : ℝ) := real_div_le_divCeil _ hvr_pos
    rw [hA_eq]
    have hbase : certC68a.nuHat k / certR ^ (k + 1) ≤ (nuUb : ℝ) / ((certVScale * S : Nat) : ℝ) :=
      calc certC68a.nuHat k / certR ^ (k + 1)
          ≤ ((certNuCutHi : ℝ) / ((certVScale * S : Nat) : ℝ)) * (certQ ^ (k - certKCut) / certR ^ (k + 1)) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnu_k (by positivity)
        _ ≤ ((certNuCutHi : ℝ) / ((certVScale * S : Nat) : ℝ)) / certR ^ (U + 1) := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hqk_R (by positivity)
        _ ≤ _ := hnuUb_ge
    calc (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (certC68a.nuHat k / certR ^ (k + 1))
        ≤ (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((nuUb : ℝ) / ((certVScale * S : Nat) : ℝ)) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((SC : ℝ) * ((nuUb : ℝ) / ((certVScale * S : Nat) : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnuSc_ge (by positivity)
  have hp2_len : p2.length = 9 := by
    simp only [p2, length_listSetAdd]
    exact hp1_res.1
  have hp2_ev : evalIntPoly p2 u ≤
      (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
        ((certC68a.JLower k + certC68a.tau k) / certR ^ (k + 1) - certC68a.nuHat k / certR ^ (k + 1)) := by
    dsimp only [p2]
    rw [evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, length_listSetAdd, hp1_res.1]; norm_num),
      evalIntPoly_listSetAdd _ (by rw [length_listSetAdd, hp1_res.1]; norm_num),
      evalIntPoly_listSetAdd _ (by rw [hp1_res.1]; norm_num)]
    simp only [Int.cast_neg, Int.ofNat_eq_natCast, Int.cast_natCast, pow_zero, mul_one, pow_one]
    have hJt_mul : ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((certC68a.JLower k + certC68a.tau k) / certR ^ (k + 1)) =
        (((k : ℝ) + 2) - certC68a.γR * (1 + ((k : ℝ) + 1) * (1 - certR))) +
        certC68a.γR * certR⁻¹ ^ (k + 1) := by
      unfold HybridCert.JLower HybridCert.tau
      change ((k : ℝ) + 1) * ((k : ℝ) + 2) *
          ((certC68a.γR * (1 - certR ^ (k + 1) * (((k : ℝ) + 2) - ((k : ℝ) + 1) * certR)) /
              (((k : ℝ) + 1) * ((k : ℝ) + 2)) +
            certR ^ (k + 1) / ((k : ℝ) + 1)) / certR ^ (k + 1)) = _
      rw [inv_pow]
      field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity, show ((k : ℝ) + 2) ≠ 0 by positivity,
        (pow_pos hR0 (k + 1)).ne']
      ring
    have h1 : evalIntPoly p1 u ≤ evalIntPoly p0 u + (SC : ℝ) * certC68a.γR * certR⁻¹ ^ (k + 1) := by
      have hh := hp1_res.2
      rw [mul_assoc _ (certR⁻¹ ^ (L + 1)), hR_pow_eq] at hh
      exact hh
    have hrhs_eq :
        ((SC : ℝ) * (((k : ℝ) + 2) - certC68a.γR * (1 + ((k : ℝ) + 1) * (1 - certR))) +
          (SC : ℝ) * certC68a.γR * certR⁻¹ ^ (k + 1)) -
          (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (certC68a.nuHat k / certR ^ (k + 1)) =
        (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
          ((certC68a.JLower k + certC68a.tau k) / certR ^ (k + 1) - certC68a.nuHat k / certR ^ (k + 1)) := by
      have := congrArg ((SC : ℝ) * ·) hJt_mul
      linarith
    calc evalIntPoly p1 u + -((A0 * nuSc : Nat) : ℝ) + -((A1 * nuSc : Nat) : ℝ) * u + -((A2 * nuSc : Nat) : ℝ) * u ^ 2
        = evalIntPoly p1 u - (((A0 : ℝ) + (A1 : ℝ) * u + (A2 : ℝ) * u ^ 2) * (nuSc : ℝ)) := by push_cast; ring
      _ ≤ (evalIntPoly p0 u + (SC : ℝ) * certC68a.γR * certR⁻¹ ^ (k + 1)) -
            ((SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * (certC68a.nuHat k / certR ^ (k + 1))) :=
            sub_le_sub h1 hnu_term
      _ = _ := by rw [hp0_ev]; exact hrhs_eq
  -- Fold over radial atoms using the shared `bernBRadStep` definition from `BlockCheckers`
  have hmain := bernBlockB_rad_fold_sound (L := L) (span := span) (k := k) (A0 := A0) (A1 := A1) (A2 := A2)
    (by omega : L < 2 ^ 24) hu0 hu1 hk_eq hLk hA_eq certRadAtoms p2
    ((SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) * ((certC68a.JLower k + certC68a.tau k) / certR ^ (k + 1) - certC68a.nuHat k / certR ^ (k + 1)))
    (fun _ h => h) hp2_len hp2_ev
  have hbpos := bernstein_pos_deg8 hmain.1 (fun j hj => by
    have hj_mem : j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
      have := Finset.mem_range.mp hj
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact of_decide_eq_true (hok j hj_mem)) hu0 hu1
  have hrad_eq : (certRadAtoms.map fun r => ((r.W : ℝ) / (WS : ℝ)) *
        betaTheta certC ((r.tNum : ℝ) / (r.tDen : ℝ)) *
        ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k).sum =
      ∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k :=
    (fin_sum_eq_list_map_sum' certRadAtoms (fun r => ((r.W : ℝ) / (WS : ℝ)) * betaTheta certC ((r.tNum : ℝ) / (r.tDen : ℝ)) * ((r.tNum : ℝ) / (r.tDen : ℝ)) ^ k)).symm
  rw [hrad_eq] at hmain
  have hfac_pos : 0 < (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / certR ^ (k + 1) := by positivity
  have hnn : 0 ≤ (certC68a.JLower k + certC68a.tau k) - certC68a.nuHat k -
      ∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k := by
    have hprod : 0 ≤ ((SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / certR ^ (k + 1)) *
        ((certC68a.JLower k + certC68a.tau k) - certC68a.nuHat k -
          ∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) := by
      have heq : ((SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / certR ^ (k + 1)) *
          ((certC68a.JLower k + certC68a.tau k) - certC68a.nuHat k -
            ∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) =
          (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            ((certC68a.JLower k + certC68a.tau k) / certR ^ (k + 1) - certC68a.nuHat k / certR ^ (k + 1)) -
          (SC : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) *
            ((∑ i : Fin certC68a.nRad, certC68a.wRad i * betaTheta certC (certC68a.tRad i) * (certC68a.tRad i) ^ k) / certR ^ (k + 1)) := by ring
      linarith [hmain.2, hbpos]
    exact nonneg_of_mul_nonneg_right hprod hfac_pos
  linarith

/-! ### 6. Final Theorem `C_68a ≥ 26377557 / 50000000` -/

lemma korenblum_admissible_c68a_aux : KorenblumAdmissible ((26377557 : ℝ) / 50000000) := by
  intro f g hf hg hdom
  have hc_eq : ((26377557 : ℝ) / 50000000) = certC := by unfold certC certCNum certCDen; norm_num
  rw [hc_eq] at hdom
  have hdom' : ∀ z ∈ annulus certC, ‖f z‖ ≤ ‖g z‖ := fun z hz => hdom z hz.1 hz.2
  have hc0 : 0 < certC := certGlobalGeom_sound.1
  have hc1 : certC < 1 := certGlobalGeom_sound.2.1
  have hq0 : 0 < certC ^ 2 := sq_pos_of_pos hc0
  have hf_sum : Summable (fun k : ℕ => ‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1)) := by
    have h := hf.2; rw [bergmanNormSq_eq_tsum hf.1] at h
    have hs := ENNReal.summable_toReal h.ne
    exact hs.congr fun k => ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (by positivity))
  have hg_sum : Summable (fun k : ℕ => ‖taylorCoeff g k‖ ^ 2 / ((k : ℝ) + 1)) := by
    have h := hg.2; rw [bergmanNormSq_eq_tsum hg.1] at h
    have hs := ENNReal.summable_toReal h.ne
    exact hs.congr fun k => ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) (by positivity))
  have hx_le : ∀ k, coeffX f g k ≤ ‖taylorCoeff f k‖ ^ 2 := fun k => by
    unfold coeffX; exact max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
  have hy_le : ∀ k, coeffY f g k ≤ ‖taylorCoeff g k‖ ^ 2 := fun k => by
    unfold coeffY; exact max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)
  have hxy_diff : ∀ k, coeffX f g k - coeffY f g k = ‖taylorCoeff f k‖ ^ 2 - ‖taylorCoeff g k‖ ^ 2 := by
    intro k; unfold coeffX coeffY
    rcases le_total (‖taylorCoeff f k‖ ^ 2) (‖taylorCoeff g k‖ ^ 2) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  have hx_sum : Summable (fun k => coeffX f g k / ((k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (coeffX_nonneg f g k) (by positivity))
      (fun k => div_le_div_of_nonneg_right (hx_le k) (by positivity)) hf_sum
  have hy_sum : Summable (fun k => coeffY f g k / ((k : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun k => div_nonneg (coeffY_nonneg f g k) (by positivity))
      (fun k => div_le_div_of_nonneg_right (hy_le k) (by positivity)) hg_sum
  have hxy_le : (∑' k, coeffX f g k / ((k : ℝ) + 1)) ≤ (∑' k, coeffY f g k / ((k : ℝ) + 1)) := by
    refine hybrid_moment_duality certC68a (betaTheta certC) ?_ ?_ (coeffX f g) (coeffY f g)
      (coeffX_nonneg f g) (coeffY_nonneg f g) hx_sum hy_sum ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht0 ht1
      by_cases heq : t = certC ^ 2
      · subst heq; unfold betaTheta sigmaTheta
        rw [div_self hq0.ne', phiInf_one' hq0.le (by nlinarith)]
        norm_num
      · have hgt : certC ^ 2 < t := lt_of_le_of_ne ht0 (Ne.symm heq)
        have hσ := sigmaTheta_pos hc0 hc1 hgt ht1
        unfold betaTheta
        have hσ1 : sigmaTheta certC t < 1 := by
          unfold sigmaTheta
          have hκ1 : phiInf (certC ^ 2) certC ^ 2 < 1 := by
            have h1 := (phiInf_enclosure hq0.le (by nlinarith) hc0.le hc1 1).2
            simp only [Finset.prod_range_one, pow_zero, mul_one] at h1
            have hlt : (1 - certC) / (1 + certC) < 1 := by rw [div_lt_one (by linarith)]; linarith
            have h0 := phiInf_pos hq0.le (by nlinarith) hc0.le hc1
            nlinarith
          have ht_pos : 0 < t := hq0.trans hgt
          have hr0 : 0 < (1 - t) / (1 + t) := div_pos (by linarith) (by linarith)
          have hr1 : (1 - t) / (1 + t) < 1 := by rw [div_lt_one (by linarith)]; linarith
          have hp1 : phiInf (certC ^ 2) (certC ^ 2 * t) ≤ 1 := by
            simpa using (phiInf_enclosure hq0.le (by nlinarith) (mul_nonneg hq0.le ht_pos.le) (by nlinarith) 0).2
          have hp2 : phiInf (certC ^ 2) (certC ^ 2 / t) ≤ 1 := by
            simpa using (phiInf_enclosure hq0.le (by nlinarith) (div_nonneg hq0.le ht_pos.le)
              ((div_lt_one ht_pos).mpr hgt) 0).2
          have hp10 := phiInf_pos hq0.le (by nlinarith) (mul_nonneg hq0.le ht_pos.le) (by nlinarith)
          have hp20 := phiInf_pos hq0.le (by nlinarith) (div_nonneg hq0.le ht_pos.le)
            ((div_lt_one ht_pos).mpr hgt)
          calc _ ≤ phiInf (certC ^ 2) certC ^ 2 * ((1 - t) / (1 + t)) * 1 * 1 := by
                have := mul_le_mul hp1 hp2 hp20.le zero_le_one
                have hk := mul_pos (sq_pos_of_pos (phiInf_pos hq0.le (by nlinarith) hc0.le hc1)) hr0
                nlinarith
            _ < 1 := by nlinarith
        exact div_nonneg (by linarith) (by linarith)
    · intro t hRt ht1
      exact (mul_le_mul_of_nonneg_right certGlobalGeom_sound.2.2.2.2.2.2.2 (by linarith)).trans
        (one_sub_betaTheta_ge_linear hc0 hc1 certGlobalGeom_sound.2.2.1 hRt ht1)
    · intro t ht0 ht1
      have hr : Real.sqrt t < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
      have h := (circle_parseval hf.1 (Real.sqrt_nonneg t) hr).summable
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffX_nonneg f g k) (pow_nonneg ht0 k))
        (fun k => mul_le_mul_of_nonneg_right (hx_le k) (pow_nonneg ht0 k)) (h.congr fun k => ?_)
      rw [pow_mul, Real.sq_sqrt ht0]
    · intro t ht0 ht1
      have hr : Real.sqrt t < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
      have h := (circle_parseval hg.1 (Real.sqrt_nonneg t) hr).summable
      refine Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffY_nonneg f g k) (pow_nonneg ht0 k))
        (fun k => mul_le_mul_of_nonneg_right (hy_le k) (pow_nonneg ht0 k)) (h.congr fun k => ?_)
      rw [pow_mul, Real.sq_sqrt ht0]
    · intro t ht0 ht1
      by_cases heq : t = certC ^ 2
      · subst heq
        have hβ1 : betaTheta certC (certC ^ 2) = 1 := by
          unfold betaTheta sigmaTheta
          rw [div_self hq0.ne', phiInf_one' hq0.le (by nlinarith)]
          norm_num
        rw [hβ1, one_mul]
        have hpf := (circle_parseval hf.1 hc0.le hc1).tsum_eq
        have hpg := (circle_parseval hg.1 hc0.le hc1).tsum_eq
        have hsf := (circle_parseval hf.1 hc0.le hc1).summable
        have hsg := (circle_parseval hg.1 hc0.le hc1).summable
        have hdom_bdry : ∀ θ : ℝ, ‖f ((certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ≤
            ‖g ((certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
          intro θ
          have hseq : Filter.Tendsto (fun n : ℕ => certC + (1 - certC) / ((n : ℝ) + 2)) Filter.atTop (nhds certC) := by
            have h0 : Filter.Tendsto (fun n : ℕ => (1 - certC) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
            simpa using h0.const_add certC
          have hpt : Filter.Tendsto (fun n : ℕ =>
              ((certC + (1 - certC) / ((n : ℝ) + 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
              Filter.atTop (nhds ((certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) :=
            (Complex.continuous_ofReal.tendsto certC |>.comp hseq).mul_const _
          have hmem_c : (certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ unitDisk := by
            have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
              rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
            simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hc0, hc1]
          have hf_t := ((hf.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hmem_c)).tendsto.comp hpt).norm
          have hg_t := ((hg.1.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hmem_c)).tendsto.comp hpt).norm
          refine le_of_tendsto_of_tendsto hf_t hg_t (Filter.Eventually.of_forall fun n => hdom' _ ⟨?_, ?_⟩)
          · have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
              rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
            have hr0 : 0 < certC + (1 - certC) / ((n : ℝ) + 2) := by
              have : 0 < (1 - certC) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
              linarith
            simp only [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            linarith [div_pos (show 0 < 1 - certC by linarith) (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
          · have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
              rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
            have hr0 : 0 < certC + (1 - certC) / ((n : ℝ) + 2) := by
              have : 0 < (1 - certC) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
              linarith
            simp only [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
            have hlt1 : (1 - certC) / ((n : ℝ) + 2) < 1 - certC :=
              div_lt_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
            linarith
        have hle : (∑' k, ‖taylorCoeff f k‖ ^ 2 * (certC ^ 2) ^ k) ≤
            ∑' k, ‖taylorCoeff g k‖ ^ 2 * (certC ^ 2) ^ k := by
          have hcf : Continuous fun θ : ℝ => ‖f ((certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 :=
            ((hf.1.continuousOn.comp_continuous (by fun_prop) fun θ => by
              have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
                rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
              simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hc0, hc1]).norm.pow 2)
          have hcg : Continuous fun θ : ℝ => ‖g ((certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 :=
            ((hg.1.continuousOn.comp_continuous (by fun_prop) fun θ => by
              have hn : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
                rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
              simp [unitDisk, Metric.mem_ball, hn, abs_of_pos hc0, hc1]).norm.pow 2)
          have hint_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖f ((certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
              (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖g ((certC : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.integral_mono_on (by positivity) (hcf.intervalIntegrable _ _)
                (hcg.intervalIntegrable _ _) fun θ _ =>
                  pow_le_pow_left₀ (norm_nonneg _) (hdom_bdry θ) 2)
              (by positivity)
          have heq_f : (∑' k, ‖taylorCoeff f k‖ ^ 2 * (certC ^ 2) ^ k) =
              ∑' k, ‖taylorCoeff f k‖ ^ 2 * certC ^ (2 * k) := tsum_congr fun k => by rw [pow_mul]
          have heq_g : (∑' k, ‖taylorCoeff g k‖ ^ 2 * (certC ^ 2) ^ k) =
              ∑' k, ‖taylorCoeff g k‖ ^ 2 * certC ^ (2 * k) := tsum_congr fun k => by rw [pow_mul]
          linarith
        have hsf' : Summable (fun k => ‖taylorCoeff f k‖ ^ 2 * (certC ^ 2) ^ k) :=
          hsf.congr fun k => by rw [← pow_mul]
        have hsg' : Summable (fun k => ‖taylorCoeff g k‖ ^ 2 * (certC ^ 2) ^ k) :=
          hsg.congr fun k => by rw [← pow_mul]
        have hsx : Summable (fun k => coeffX f g k * (certC ^ 2) ^ k) :=
          Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffX_nonneg f g k) (by positivity))
            (fun k => mul_le_mul_of_nonneg_right (hx_le k) (by positivity)) hsf'
        have hsy : Summable (fun k => coeffY f g k * (certC ^ 2) ^ k) :=
          Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffY_nonneg f g k) (by positivity))
            (fun k => mul_le_mul_of_nonneg_right (hy_le k) (by positivity)) hsg'
        have hdiff := hsx.tsum_sub hsy
        have hdiff2 := hsf'.tsum_sub hsg'
        have heq_sub : (∑' k, coeffX f g k * (certC ^ 2) ^ k) - ∑' k, coeffY f g k * (certC ^ 2) ^ k =
            (∑' k, ‖taylorCoeff f k‖ ^ 2 * (certC ^ 2) ^ k) - ∑' k, ‖taylorCoeff g k‖ ^ 2 * (certC ^ 2) ^ k := by
          rw [← hdiff, ← hdiff2]; congr 1; ext k; rw [← sub_mul, ← sub_mul, hxy_diff k]
        linarith
      · have hgt : certC ^ 2 < t := lt_of_le_of_ne ht0 (Ne.symm heq)
        have hcr : certC < Real.sqrt t := by rw [← Real.sqrt_sq hc0.le]; exact Real.sqrt_lt_sqrt hq0.le hgt
        have hr1 : Real.sqrt t < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
        have h := circle_estimate_theta hc0 hcr hr1 hf.1 hg.1 hdom'
        simpa only [Real.sq_sqrt (hq0.le.trans ht0)] using h
    · intro s hs
      have h := annular_hardy_kernel_ineq hc0 hc1 hf.1 hg.1 hdom' hs
      have hsf' : Summable (fun k => ‖taylorCoeff f k‖ ^ 2 * (certC ^ 2) ^ k) :=
        (circle_parseval hf.1 hc0.le hc1).summable.congr fun k => by rw [← pow_mul]
      have hsg' : Summable (fun k => ‖taylorCoeff g k‖ ^ 2 * (certC ^ 2) ^ k) :=
        (circle_parseval hg.1 hc0.le hc1).summable.congr fun k => by rw [← pow_mul]
      have hkf : Summable (fun k => ‖taylorCoeff f k‖ ^ 2 * kernelWeight (certC ^ 2) s k) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (kernelWeight_nonneg hq0.le hs k))
          (fun k => mul_le_mul_of_nonneg_left (kernelWeight_le_one_add_div hq0.le hs k) (sq_nonneg _))
          ((hsf'.mul_left ((1 + s) / s)).congr fun k => by ring)
      have hkg : Summable (fun k => ‖taylorCoeff g k‖ ^ 2 * kernelWeight (certC ^ 2) s k) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (kernelWeight_nonneg hq0.le hs k))
          (fun k => mul_le_mul_of_nonneg_left (kernelWeight_le_one_add_div hq0.le hs k) (sq_nonneg _))
          ((hsg'.mul_left ((1 + s) / s)).congr fun k => by ring)
      have hsx : Summable (fun k => coeffX f g k * kernelWeight (certC ^ 2) s k) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffX_nonneg f g k) (kernelWeight_nonneg hq0.le hs k))
          (fun k => mul_le_mul_of_nonneg_right (hx_le k) (kernelWeight_nonneg hq0.le hs k)) hkf
      have hsy : Summable (fun k => coeffY f g k * kernelWeight (certC ^ 2) s k) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (coeffY_nonneg f g k) (kernelWeight_nonneg hq0.le hs k))
          (fun k => mul_le_mul_of_nonneg_right (hy_le k) (kernelWeight_nonneg hq0.le hs k)) hkg
      have heq : (∑' k, coeffX f g k * kernelWeight (certC ^ 2) s k) -
          ∑' k, coeffY f g k * kernelWeight (certC ^ 2) s k =
          (∑' k, ‖taylorCoeff f k‖ ^ 2 * kernelWeight (certC ^ 2) s k) -
          ∑' k, ‖taylorCoeff g k‖ ^ 2 * kernelWeight (certC ^ 2) s k := by
        rw [← hsx.tsum_sub hsy, ← hkf.tsum_sub hkg]; congr 1; ext k; rw [← sub_mul, ← sub_mul, hxy_diff k]
      change (∑' k, coeffX f g k * kernelWeight (certC ^ 2) s k) ≤
        ∑' k, coeffY f g k * kernelWeight (certC ^ 2) s k
      linarith
    · intro k
      by_cases h1 : k < certKCut
      · exact (low_degrees_valid h1).1
      · by_cases h2 : certKATail ≤ k
        · exact tailA_sound h2
        · obtain ⟨b, hb_mem, hbL, hbU, hbU_le⟩ := checkContiguous_sound certKCut (certKATail - 1) certBlocksA
            certBlocksA_contiguous k (by omega) (by omega)
          have hbok := (List.all_eq_true.mp bernA_all_valid) b hb_mem
          exact bernBlockA_sound hbok (by unfold certKATail at hbU_le; omega) hbL hbU
    · intro k
      by_cases h1 : k < certKCut
      · exact (low_degrees_valid h1).2
      · by_cases h2 : certKBTail ≤ k
        · exact tailB_sound h2
        · obtain ⟨b, hb_mem, hbL, hbU, hbU_le⟩ := checkContiguous_sound certKCut certKBTail certBlocksB
            certBlocksB_contiguous k (by omega) (by omega)
          have hbok := (List.all_eq_true.mp bernB_all_valid) b hb_mem
          exact bernBlockB_sound hbok (certBlocksB_ge_cut b hb_mem) (by unfold certKBTail at hbU_le; omega)
            (certBlocksB_RU1Lo_pos b hb_mem) hbL hbU
  have hreal_le : (∑' k, ‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1)) ≤
      ∑' k, ‖taylorCoeff g k‖ ^ 2 / ((k : ℝ) + 1) := by
    have heq : (∑' k, coeffX f g k / ((k : ℝ) + 1)) - ∑' k, coeffY f g k / ((k : ℝ) + 1) =
        (∑' k, ‖taylorCoeff f k‖ ^ 2 / ((k : ℝ) + 1)) - ∑' k, ‖taylorCoeff g k‖ ^ 2 / ((k : ℝ) + 1) := by
      rw [← hx_sum.tsum_sub hy_sum, ← hf_sum.tsum_sub hg_sum]; congr 1; ext k
      rw [← sub_div, ← sub_div, hxy_diff k]
    linarith
  rw [bergmanNormSq_eq_tsum hf.1, bergmanNormSq_eq_tsum hg.1,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (sq_nonneg _) (by positivity)) hf_sum,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (sq_nonneg _) (by positivity)) hg_sum]
  exact ENNReal.ofReal_le_ofReal hreal_le

lemma korenblum_const_ge_c68a_aux :
    ((26377557 : ℝ) / 50000000) ≤ korenblumConst := by
  unfold korenblumConst
  refine le_csSup ?_ ⟨by norm_num, by norm_num, korenblum_admissible_c68a_aux⟩
  exact ⟨1, fun c hc => hc.2.1.le⟩

end Korenblum68a
