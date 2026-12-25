module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

public import Korenblum68a.CertData

/-!
# Pure-`Nat` / `Int` Executable Certificate Checkers (`c = 26377557 / 50000000 = 0.52755114`)

Verifies via pure Lean 4 kernel reduction (`by decide`):
1. Validity of all radial atoms (including precomputed `Φ_{64}` upper bounds `bHi` and
   `exp(-nlHi) ≤ t/R ≤ exp(-nlLo)` Taylor log bounds) and all 21 kernel chunks.
2. All low degrees `0 ≤ k < 1560` via sliced pure-`Nat` checks.
3. All 95 degree-6 Bernstein blocks covering `[1560, 3286974]` (`A_k ≥ 0`) and all
   68 degree-8 Bernstein blocks covering `[1560, 2230322]` (`B_k ≥ 0`), using exact
   division-free scaled integer Bernstein conversion (`60` for deg 6, `280` for deg 8).
4. Analytic tails `Tail A` (`k ≥ 3286975`) and `Tail B` (`k ≥ 2230322`), plus the
   certified `nu_cut` upper bound at `k_cut = 1560`.

Pure `Nat` / `Int` kernel checker without floating-point or external trust assumptions.
-/

@[expose] public section

namespace Korenblum68a

/-! ### 1. Exact Integer Floor / Ceil / Binary Power Primitives -/

/-- Ceiling division for `Nat` (`b > 0`). -/
def divCeil (a b : Nat) : Nat := (a + b - 1) / b

/-- Exact floor division for `Int` by positive `Nat` (`Int.ediv` rounds toward `-∞`). -/
def iFloorDiv (a : Int) (b : Nat) : Int := a / (b : Int)

/-- Structural-recursion binary exponentiation producing certified `[lo, hi]` bounds
at scale `sc` for `x ^ n` given `bLo / sc ≤ x ≤ bHi / sc` and `n < 2 ^ fuel`. -/
def powBoundsFuel : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _, _, rLo, rHi => (rLo, rHi)
  | fuel + 1, sc, bLo, bHi, n, rLo, rHi =>
    if n == 0 then (rLo, rHi)
    else
      let rLo' := if n % 2 == 1 then (rLo * bLo) / sc else rLo
      let rHi' := if n % 2 == 1 then divCeil (rHi * bHi) sc else rHi
      let n' := n / 2
      if n' == 0 then (rLo', rHi')
      else
        powBoundsFuel fuel sc ((bLo * bLo) / sc) (divCeil (bHi * bHi) sc) n' rLo' rHi'

def powBounds (sc bLo bHi n : Nat) : Nat × Nat :=
  powBoundsFuel 24 sc bLo bHi n sc sc

/-! ### 2. `Φ_N` Pure-`Nat` Enclosure & Parameter Validation -/

/-- Pure-`Nat` `[lo, hi]` bounds at scale `sc` on `Phi(xNum/xDen)` using `N` factors. -/
def phiBoundsAux (qNum qDen sc : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0, pLo, pHi, _xqLo, xqHi =>
    if sc ≤ xqHi then (0, pHi)
    else
      let epsHi := divCeil (2 * xqHi * qDen * sc) ((sc - xqHi) * (qDen - qNum))
      if sc ≤ epsHi then (0, pHi)
      else ((pLo * (sc - epsHi)) / sc, pHi)
  | n + 1, pLo, pHi, xqLo, xqHi =>
    let fLo := ((sc - xqHi) * sc) / (sc + xqHi)
    let fHi := divCeil ((sc - xqLo) * sc) (sc + xqLo)
    phiBoundsAux qNum qDen sc n
      ((pLo * fLo) / sc) (divCeil (pHi * fHi) sc)
      ((xqLo * qNum) / qDen) (divCeil (xqHi * qNum) qDen)

def phiBounds (qNum qDen N sc xNum xDen : Nat) : Nat × Nat :=
  phiBoundsAux qNum qDen sc N sc sc ((xNum * sc) / xDen) (divCeil (xNum * sc) xDen)

/-- Check `certKappaLo ≤ certScale * Φ(c)^2` and `certGammaNum / certGammaDen ≤ γ_R`. -/
def checkGlobalGeom : Bool :=
  let S := certScale
  let (pcLo, _) := phiBounds certQNum certQDen certPhiN S certCNum certCDen
  let kLo := (pcLo * pcLo) / S
  let (pR1Lo, _) := phiBounds certQNum certQDen certPhiN S (certQNum * certRNum) (certQDen * certRDen)
  let (pR2Lo, _) := phiBounds certQNum certQDen certPhiN S (certQNum * certRDen) (certQDen * certRNum)
  let kRLo := (((certKappaLo * pR1Lo) / (2 * S)) * pR2Lo) / S
  let gRLo := (2 * kRLo * certRDen * S) / (certRDen * S + kRLo * (certRDen - certRNum))
  decide (certCNum * certCNum = certQNum) &&
  decide (certCDen * certCDen = certQDen) &&
  decide (0 < certCNum) && decide (certCNum < certCDen) &&
  decide (certQNum * certRDen < certRNum * certQDen) && decide (certRNum < certRDen) &&
  decide (certKappaLo ≤ kLo) &&
  decide (certGammaNum * S ≤ gRLo * certGammaDen) &&
  decide (0 < certGammaNum) && decide (certGammaNum < certGammaDen)

theorem certGlobalGeom_valid : checkGlobalGeom = true := by decide +kernel

/-- Check one radial atom's range, `β(t_i) ≤ bHi/S`, and `[nlLo/L, nlHi/L]` log bounds.
To certify `exp(-nlHi/L) ≤ r ≤ exp(-nlLo/L)` without giant exponents, split `nl = K * step`
where `step ≤ 1/2` (pick `K = 4` so max `-log(q/R) / 4 ≈ 0.32 ≤ 1/2`) and apply `exp_neg_ge_taylor5`
/ `exp_neg_le_taylor6` on `step` raised to the `K`-th power via `powBounds`! -/
def expNegStepBounds (sc xLo xHi : Nat) : Nat × Nat :=
  -- For 0 ≤ x ≤ 1/2 (scaled by sc):
  -- lower = 1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120  (alternating deg-5)
  -- upper = 1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 + x^6/720  (alternating deg-6)
  let xLo2 := (xLo * xLo) / sc; let xHi2 := divCeil (xHi * xHi) sc
  let xLo3 := (xLo2 * xLo) / sc; let xHi3 := divCeil (xHi2 * xHi) sc
  let xLo4 := (xLo3 * xLo) / sc; let xHi4 := divCeil (xHi3 * xHi) sc
  let xLo5 := (xLo4 * xLo) / sc; let xHi5 := divCeil (xHi4 * xHi) sc
  let xHi6 := divCeil (xHi5 * xHi) sc
  let posLo := sc + xLo2 / 2 + xLo4 / 24
  let negHi := xHi + divCeil xHi3 6 + divCeil xHi5 120
  let lo := if negHi ≤ posLo then posLo - negHi else 0
  let posHi := sc + divCeil xHi2 2 + divCeil xHi4 24 + divCeil xHi6 720
  let negLo := xLo + xLo3 / 6 + xLo5 / 120
  let hi := if negLo ≤ posHi then posHi - negLo else 0
  (lo, hi)

def checkLogBounds (num den nlLo nlHi : Nat) : Bool :=
  let L := certLogScale
  let sHi := divCeil nlHi 4
  if decide (2 * sHi ≤ L) then
    let (_, eHiStep_at_hi) := expNegStepBounds L (nlHi / 4) (divCeil nlHi 4)
    let eH2 := divCeil (eHiStep_at_hi * eHiStep_at_hi) L
    let eH4 := divCeil (eH2 * eH2) L
    let (eLoStep_at_lo, _) := expNegStepBounds L (nlLo / 4) (divCeil nlLo 4)
    let eL2 := (eLoStep_at_lo * eLoStep_at_lo) / L
    let eL4 := (eL2 * eL2) / L
    decide (nlLo ≤ nlHi) && decide (eH4 * den ≤ num * L) && decide (num * L ≤ eL4 * den)
  else false

def checkRadAtom (ra : RadAtom) : Bool :=
  decide (0 < ra.tDen) &&
  decide (certQNum * ra.tDen ≤ ra.tNum * certQDen) &&
  decide (ra.tNum * certRDen ≤ certRNum * ra.tDen) &&
  (if ra.tNum * certQDen == certQNum * ra.tDen then
    decide (certScale ≤ ra.bHi)
   else
    let p1Lo := (phiBounds certQNum certQDen certPhiN certScale (certQNum * ra.tNum) (certQDen * ra.tDen)).1
    let p2Lo := (phiBounds certQNum certQDen certPhiN certScale (certQNum * ra.tDen) (certQDen * ra.tNum)).1
    let sigLo := ((((certKappaLo * (ra.tDen - ra.tNum)) / (ra.tDen + ra.tNum)) * p1Lo) / certScale * p2Lo) / certScale
    let bHiCalc := divCeil ((certScale - sigLo) * certScale) (certScale + sigLo)
    decide (sigLo < certScale) && decide (bHiCalc ≤ ra.bHi)) &&
  checkLogBounds (ra.tNum * certRDen) (ra.tDen * certRNum) ra.nlLo ra.nlHi

theorem certRadAtoms_valid : certRadAtoms.all checkRadAtom = true := by decide +kernel

theorem certRNlog_valid : checkLogBounds certRNum certRDen certRNlogLo certRNlogHi = true := by decide +kernel

/-! ### 3. Kernel Chunk Validation & Precomputed `q^d` Table (`0 ≤ d ≤ 36`) -/

def checkKernAtom (ka : KernAtom) : Bool :=
  decide (ka.m ≤ certMMax) &&
  decide (ka.cNum ≤ certKernCDen) &&
  decide (certQNum * certKernCDen < ka.cNum * certQDen)

def checkKernChunk (ch : KernChunk) : Bool :=
  let vSumCalc := ch.atoms.foldl (fun acc ka => acc + ka.V) 0
  decide (vSumCalc = ch.vSum) &&
  ch.atoms.all fun ka => checkKernAtom ka && decide (ch.mMin ≤ ka.m) && decide (ka.m ≤ ch.mMax)

theorem certKernChunks_valid : certKernChunks.all checkKernChunk = true := by decide +kernel

def buildQTableAux : Nat → Nat → Nat → List (Nat × Nat)
  | 0, lo, hi => [(lo, hi)]
  | n + 1, lo, hi =>
    (lo, hi) :: buildQTableAux n ((lo * certQNum) / certQDen) (divCeil (hi * certQNum) certQDen)

def qPowTable : List (Nat × Nat) :=
  buildQTableAux certWBand certScale certScale

def listGetPair (qt : List (Nat × Nat)) (d : Nat) : Nat × Nat :=
  (qt.drop d).headD (0, certScale)

/-- Verify `certNuCutHi` upper-bounds `V_SCALE * S * nuHat(k_cut)`. -/
def checkNuCutHi : Bool :=
  let S := certScale
  let qLo := (certQNum * S) / certQDen
  let qHi := divCeil (certQNum * S) certQDen
  let total := certKernChunks.foldl (fun acc ch =>
    ch.atoms.foldl (fun a ka =>
      if ka.m < certKCut then
        let (_, qdHi) := powBounds S qLo qHi (certKCut - ka.m)
        a + ka.V * divCeil (2 * certKernCDen * qdHi) ka.cNum
      else a + 0) acc) 0
  decide (certMMax < certKCut) && decide (total ≤ certNuCutHi)

theorem certNuCutHi_valid : checkNuCutHi = true := by decide +kernel

/-! ### 4. Pure-`Nat` Kernel Weight & Sliced Low-Degree Checker (`0 ≤ k < 1560`) -/

def evalKernAtomBounds (qt : List (Nat × Nat)) (qW : Nat) (k : Nat) (ka : KernAtom) : Nat × Nat :=
  let S := certScale
  let cD := certKernCDen
  if k + certWBand ≤ ka.m then
    (S - qW, S + qW)
  else if ka.m + certWBand ≤ k then
    (0, 8 * qW)
  else
    let (qmLo, qmHi) := if ka.m < certWBand then listGetPair qt ka.m else (0, qW)
    let numLo := cD * S + ka.cNum * qmLo
    let numHi := cD * S + ka.cNum * qmHi
    if k ≤ ka.m then
      let (qdLo, qdHi) := listGetPair qt (ka.m - k)
      let denLo := cD * S + ka.cNum * qdLo
      let denHi := cD * S + ka.cNum * qdHi
      ((numLo * S) / denHi, divCeil (numHi * S) denLo)
    else
      let (qdLo, qdHi) := listGetPair qt (k - ka.m)
      let rLo := (cD * qdLo * S) / (cD * qdLo + ka.cNum * S)
      let rHi := divCeil (cD * qdHi * S) (cD * qdHi + ka.cNum * S)
      ((numLo * rLo) / (cD * S), divCeil (numHi * rHi) (cD * S))

def evalNuBounds (qt : List (Nat × Nat)) (qW : Nat) (k : Nat) : Nat × Nat :=
  let S := certScale
  let qLeft := 8 * qW
  certKernChunks.foldl (fun (accLo, accHi) ch =>
    if k + certWBand ≤ ch.mMin then
      (accLo + ch.vSum * (S - qW), accHi + ch.vSum * (S + qW))
    else if ch.mMax + certWBand ≤ k then
      (accLo, accHi + ch.vSum * qLeft)
    else
      ch.atoms.foldl (fun (aLo, aHi) ka =>
        let (hLo, hHi) := evalKernAtomBounds qt qW k ka
        (aLo + ka.V * hLo, aHi + ka.V * hHi)) (accLo, accHi)
  ) (0, 0)

def radStep (st : List (RadAtom × Nat × Nat)) : List (RadAtom × Nat × Nat) :=
  st.map fun (r, lo, hi) => (r, (lo * r.tNum) / r.tDen, divCeil (hi * r.tNum) r.tDen)

def checkLowStep (qt : List (Nat × Nat)) (qW : Nat) (k : Nat)
    (st : List (RadAtom × Nat × Nat)) (RLo RHi : Nat) : Bool :=
  let S := certScale
  let S2 := S * S
  let (nuLo, nuHi) := evalNuBounds qt qW k
  let (radALo, radBHiS) := st.foldl (fun (aLo, bHi) (r, lo, hi) =>
    (aLo + r.W * lo, bHi + r.W * r.bHi * hi)) (0, 0)
  let okA := decide (RHi * certVScale ≤ (k + 1) * (radALo * certVRatio + nuLo))
  let lhsB := certGammaNum * certRDen * certVScale * S2 +
    RLo * certVScale * S * ((k + 2) * (certGammaDen - certGammaNum) * certRDen +
      certGammaNum * (k + 1) * certRNum)
  let rhsB := certGammaDen * certRDen * (k + 1) * (k + 2) * (radBHiS * certVRatio + nuHi * S)
  okA && decide (rhsB ≤ lhsB)

def checkLowRun (qt : List (Nat × Nat)) (qW : Nat) :
    Nat → Nat → List (RadAtom × Nat × Nat) → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | steps + 1, k, st, RLo, RHi =>
    checkLowStep qt qW k st RLo RHi &&
    checkLowRun qt qW steps (k + 1) (radStep st)
      ((RLo * certRNum) / certRDen) (divCeil (RHi * certRNum) certRDen)

def checkLowSlice (kStart len : Nat) : Bool :=
  let qt := qPowTable
  let qW := (listGetPair qt certWBand).2
  let S := certScale
  let st0 := certRadAtoms.map fun r =>
    (r, powBounds S ((r.tNum * S) / r.tDen) (divCeil (r.tNum * S) r.tDen) kStart)
  let (RLo0, RHi0) := powBounds S ((certRNum * S) / certRDen) (divCeil (certRNum * S) certRDen) (kStart + 1)
  checkLowRun qt qW len kStart st0 RLo0 RHi0

-- 13 balanced slices of 120 degrees covering 0..1559.
theorem low_slice_0 : checkLowSlice 0 120 = true := by decide +kernel
theorem low_slice_1 : checkLowSlice 120 120 = true := by decide +kernel
theorem low_slice_2 : checkLowSlice 240 120 = true := by decide +kernel
theorem low_slice_3 : checkLowSlice 360 120 = true := by decide +kernel
theorem low_slice_4 : checkLowSlice 480 120 = true := by decide +kernel
theorem low_slice_5 : checkLowSlice 600 120 = true := by decide +kernel
theorem low_slice_6 : checkLowSlice 720 120 = true := by decide +kernel
theorem low_slice_7 : checkLowSlice 840 120 = true := by decide +kernel
theorem low_slice_8 : checkLowSlice 960 120 = true := by decide +kernel
theorem low_slice_9 : checkLowSlice 1080 120 = true := by decide +kernel
theorem low_slice_10 : checkLowSlice 1200 120 = true := by decide +kernel
theorem low_slice_11 : checkLowSlice 1320 120 = true := by decide +kernel
theorem low_slice_12 : checkLowSlice 1440 120 = true := by decide +kernel

/-! ### 5. Exact Division-Free Integer Bernstein Block Checkers (deg 6 A & deg 8 B) -/

def listSetAdd (xs : List Int) (idx : Nat) (val : Int) : List Int :=
  match xs, idx with
  | [], _ => []
  | x :: rest, 0 => (x + val) :: rest
  | x :: rest, i + 1 => x :: listSetAdd rest i val

def listGetInt (xs : List Int) (idx : Nat) : Int :=
  (xs.drop idx).headD 0

/-- Scaled Bernstein coefficient rows `C(j,m) * (60 / C(6,m))` for degree 6 (`lcm = 60`). -/
def bernRow6 (j : Nat) : List (Nat × Nat) :=
  match j with
  | 0 => [(0, 60)]
  | 1 => [(0, 60), (1, 10)]
  | 2 => [(0, 60), (1, 20), (2, 4)]
  | 3 => [(0, 60), (1, 30), (2, 12), (3, 3)]
  | 4 => [(0, 60), (1, 40), (2, 24), (3, 12), (4, 4)]
  | 5 => [(0, 60), (1, 50), (2, 40), (3, 30), (4, 20), (5, 10)]
  | 6 => [(0, 60), (1, 60), (2, 60), (3, 60), (4, 60), (5, 60), (6, 60)]
  | _ => []

/-- Scaled Bernstein coefficient rows `C(j,m) * (280 / C(8,m))` for degree 8 (`lcm = 280`). -/
def bernRow8 (j : Nat) : List (Nat × Nat) :=
  match j with
  | 0 => [(0, 280)]
  | 1 => [(0, 280), (1, 35)]
  | 2 => [(0, 280), (1, 70), (2, 10)]
  | 3 => [(0, 280), (1, 105), (2, 30), (3, 5)]
  | 4 => [(0, 280), (1, 140), (2, 60), (3, 20), (4, 4)]
  | 5 => [(0, 280), (1, 175), (2, 100), (3, 50), (4, 20), (5, 5)]
  | 6 => [(0, 280), (1, 210), (2, 150), (3, 100), (4, 60), (5, 30), (6, 10)]
  | 7 => [(0, 280), (1, 245), (2, 210), (3, 175), (4, 140), (5, 105), (6, 70), (7, 35)]
  | 8 => [(0, 280), (1, 280), (2, 280), (3, 280), (4, 280), (5, 280), (6, 280), (7, 280), (8, 280)]
  | _ => []

/-- Check one degree-6 Bernstein block `[L, U]` for `A_k ≥ 0` using exact integer arithmetic.
All coefficients `p[0..6]` are scaled by `certWScale * certScale * certScale` (`10^72`). -/
def checkBernBlockA (blk : Nat × Nat) : Bool :=
  let (L, U) := blk
  if U < L then false
  else
    let span := U - L
    let S := certScale
    let LS := certLogScale
    let SC := certWScale * S * S -- 10^72
    let p0 : List Int := [-(Int.ofNat (certRNum * SC / certRDen)), 0, 0, 0, 0, 0, 0]
    let p := certRadAtoms.foldl (fun acc r =>
      if r.tNum * certRDen == certRNum * r.tDen then
        let c0 := Int.ofNat (r.W * S * S * (L + 1))
        let c1 := Int.ofNat (r.W * S * S * span)
        listSetAdd (listSetAdd acc 0 c0) 1 c1
      else
        let rn := r.tNum * certRDen
        let rd := r.tDen * certRNum
        let (rLo, _) := powBounds S ((rn * S) / rd) (divCeil (rn * S) rd) L
        let coef := r.W * rLo -- at scale certWScale * S
        if coef == 0 then acc
        else
          let cLo := span * r.nlLo
          let cHi := span * r.nlHi
          -- Track (cLo^m / LS^m, cHi^m / LS^m) at scale S = 10^24.
          let step (st : List Int × Nat × Nat × Nat) (m : Nat) : List Int × Nat × Nat × Nat :=
            let (a, pLo, pHi, fact) := st
            let fact' := if m == 0 then 1 else fact * m
            let qLo : Int :=
              if m % 2 == 0 then Int.ofNat (pLo / fact')
              else -(Int.ofNat (divCeil pHi fact'))
            let t0 := Int.ofNat (coef * (L + 1)) * qLo
            let t1 := Int.ofNat (coef * span) * qLo
            let a' := listSetAdd (listSetAdd a m t0) (m + 1) t1
            (a', (pLo * cLo) / LS, divCeil (pHi * cHi) LS, fact')
          ([0, 1, 2, 3, 4, 5].foldl step (acc, S, S, 1)).1
    ) p0
    -- Every scaled Bernstein coefficient 60 * b_j must be strictly positive.
    ([0, 1, 2, 3, 4, 5, 6].all fun j =>
      let bj := (bernRow6 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int)
      decide (0 < bj))

/-- One Taylor step for `exp(cR * u)` in `checkBernBlockB`, using direct pair projections. -/
def bernBExpPosStep (invRL1Lo cRLo : Nat) (st : List Int × Nat × Nat) (m : Nat) :
    List Int × Nat × Nat :=
  let fact' := if m == 0 then 1 else st.2.2 * m
  let qLo := st.2.1 / fact'
  let term := Int.ofNat ((certGammaNum * certRDen * certWScale * certScaleB * invRL1Lo * qLo) / certScale)
  (listSetAdd st.1 m term, (st.2.1 * cRLo) / certLogScale, fact')

/-- One Taylor step for `exp(-c * u)` in `checkBernBlockB`, using direct pair projections. -/
def bernBExpNegStep (A0 A1 A2 coef cLo cHi : Nat)
    (st : List Int × Nat × Nat × Nat) (m : Nat) : List Int × Nat × Nat × Nat :=
  let fact' := if m == 0 then 1 else st.2.2.2 * m
  -- Upper bound on (-c)^m / factorial(m) at scale S
  let qHi : Int :=
    if m % 2 == 0 then Int.ofNat (divCeil st.2.2.1 fact')
    else -(Int.ofNat (st.2.1 / fact'))
  -- Subtract (A_j * coef * qHi) / S (floor of negation gives upper bound)
  let subTerm (Aj : Nat) : Int :=
    iFloorDiv (-(Int.ofNat (Aj * coef) * qHi)) certScale
  let a' := listSetAdd (listSetAdd (listSetAdd st.1 m (subTerm A0))
    (m + 1) (subTerm A1)) (m + 2) (subTerm A2)
  (a', (st.2.1 * cLo) / certLogScale, divCeil (st.2.2.1 * cHi) certLogScale, fact')

/-- One radial-atom fold step for `checkBernBlockB`, using direct pair projections. -/
def bernBRadStep (L span A0 A1 A2 : Nat) (acc : List Int) (r : RadAtom) : List Int :=
  let wbHi := divCeil (r.W * r.bHi * certRDen) certRNum
  if r.tNum * certRDen == certRNum * r.tDen then
    let c := Int.ofNat (certGammaDen * certRDen * wbHi * certScaleB)
    listSetAdd (listSetAdd (listSetAdd acc 0 (-(Int.ofNat (A0 * c.toNat))))
      1 (-(Int.ofNat (A1 * c.toNat)))) 2 (-(Int.ofNat (A2 * c.toNat)))
  else
    let rn := r.tNum * certRDen
    let rd := r.tDen * certRNum
    let rHiB := (powBounds certScaleB ((rn * certScaleB) / rd) (divCeil (rn * certScaleB) rd) L).2
    let coef := certGammaDen * certRDen * wbHi * rHiB
    if 2 * rn < rd then
      listSetAdd (listSetAdd (listSetAdd acc 0 (-(Int.ofNat (A0 * coef))))
        1 (-(Int.ofNat (A1 * coef)))) 2 (-(Int.ofNat (A2 * coef)))
    else
      let cLo := span * r.nlLo
      let cHi := span * r.nlHi
      ([0, 1, 2, 3, 4, 5, 6].foldl (bernBExpNegStep A0 A1 A2 coef cLo cHi)
        (acc, certScale, certScale, 1)).1

/-- Check one degree-8 Bernstein block `[L, U]` for `B_k ≥ 0` using exact integer arithmetic.
All coefficients `p[0..8]` are scaled by `certGammaDen * certRDen * certWScale * certScaleB * certScale`. -/
def checkBernBlockB (blk : Nat × Nat) : Bool :=
  let (L, U) := blk
  if U < L then false
  else
    let span := U - L
    let S := certScale
    let SB := certScaleB
    let GD := certGammaDen
    let GN := certGammaNum
    let RD := certRDen
    let RN := certRNum
    let WS := certWScale
    -- Common denominator scale: SC = GD * RD * WS * SB * S
    let K_G := RD * WS * SB * S
    let A0 := (L + 1) * (L + 2)
    let A1 := (2 * L + 3) * span
    let A2 := span * span
    let p0 : List Int := [
      Int.ofNat ((L + 2) * GD * RD * WS * SB * S) -
        Int.ofNat (GN * K_G + GN * (L + 1) * (RD - RN) * WS * SB * S),
      Int.ofNat (span * GD * RD * WS * SB * S) -
        Int.ofNat (GN * span * (RD - RN) * WS * SB * S),
      0, 0, 0, 0, 0, 0, 0
    ]
    -- + gR * R^{-(L+1)} * sum_{m=0}^8 (cRLo)^m / factorial(m)
    let RL1Hi := (powBounds S ((RN * S) / RD) (divCeil (RN * S) RD) (L + 1)).2
    let invRL1Lo := (S * S) / RL1Hi
    let cRLo := span * certRNlogLo
    let p1 := ([0, 1, 2, 3, 4, 5, 6, 7, 8].foldl (bernBExpPosStep invRL1Lo cRLo) (p0, S, 1)).1
    -- - (k+1)(k+2) * (nu_cut / R^{U+1})
    let RU1Lo := (powBounds S ((RN * S) / RD) (divCeil (RN * S) RD) (U + 1)).1
    let nuUb := divCeil (certNuCutHi * S) RU1Lo
    let nuSc := divCeil (GD * RD * nuUb * SB) certVRatio
    let p2 := listSetAdd (listSetAdd (listSetAdd p1 0 (-(Int.ofNat (A0 * nuSc))))
      1 (-(Int.ofNat (A1 * nuSc)))) 2 (-(Int.ofNat (A2 * nuSc)))
    -- - (k+1)(k+2) * sum_i (W_i * bHi_i / R) * r_i^L_hi * exp(-c_i u)_hi
    let p := certRadAtoms.foldl (bernBRadStep L span A0 A1 A2) p2
    ([0, 1, 2, 3, 4, 5, 6, 7, 8].all fun j =>
      let bj := (bernRow8 j).foldl (fun s (m, wt) => s + Int.ofNat wt * listGetInt p m) (0 : Int)
      decide (0 < bj))

def checkContiguous : Nat → Nat → List (Nat × Nat) → Bool
  | cur, kEnd, [] => decide (cur = kEnd + 1)
  | cur, kEnd, (L, U) :: rest =>
    decide (L = cur) && decide (L ≤ U) && checkContiguous (U + 1) kEnd rest

theorem certBlocksA_contiguous :
    checkContiguous certKCut (certKATail - 1) certBlocksA = true := by decide +kernel

theorem certBlocksB_contiguous :
    checkContiguous certKCut certKBTail certBlocksB = true := by decide +kernel

-- Slice the 95 A-blocks into 5 chunks of 19 and the 68 B-blocks into 4 chunks of 17
theorem bernA_valid_0 : (certBlocksA.take 19).all checkBernBlockA = true := by decide +kernel
theorem bernA_valid_1 : ((certBlocksA.drop 19).take 19).all checkBernBlockA = true := by decide +kernel
theorem bernA_valid_2 : ((certBlocksA.drop 38).take 19).all checkBernBlockA = true := by decide +kernel
theorem bernA_valid_3 : ((certBlocksA.drop 57).take 19).all checkBernBlockA = true := by decide +kernel
theorem bernA_valid_4 : (certBlocksA.drop 76).all checkBernBlockA = true := by decide +kernel

theorem bernB_valid_0 : (certBlocksB.take 17).all checkBernBlockB = true := by decide +kernel
theorem bernB_valid_1 : ((certBlocksB.drop 17).take 17).all checkBernBlockB = true := by decide +kernel
theorem bernB_valid_2 : ((certBlocksB.drop 34).take 17).all checkBernBlockB = true := by decide +kernel
theorem bernB_valid_3 : (certBlocksB.drop 51).all checkBernBlockB = true := by decide +kernel

/-! ### 6. Analytic Tail A & Tail B Checkers -/

def checkTailA : Bool :=
  match certRadAtoms.getLast? with
  | none => false
  | some rR =>
    decide (rR.tNum * certRDen = certRNum * rR.tDen) &&
    decide (certRNum * certWScale ≤ rR.W * (certKATail + 1) * certRDen)

theorem certTailA_valid : checkTailA = true := by decide +kernel

def checkTailB : Bool :=
  let S := certScale
  let qLo := (certQNum * S) / certQDen
  let qHi := divCeil (certQNum * S) certQDen
  let kerOk := certKernChunks.all fun ch =>
    ch.atoms.all fun ka =>
      let (_, qdHi) := powBounds S qLo qHi (certKBTail + 1 - ka.m)
      decide (qdHi * (certRDen - certRNum) * certKernCDen * certQDen <
        ka.cNum * (certRNum * certQDen - certQNum * certRDen) * S)
  let r1Lo := (certTailBR1Num * S) / certTailBR1Den
  let r1Hi := divCeil (certTailBR1Num * S) certTailBR1Den
  let (r1kLo, _) := powBounds S r1Lo r1Hi certKBTail
  let (_, qDiffHi) := powBounds S qLo qHi (certKBTail - certKCut)
  let radSumHi := certRadAtoms.foldl (fun acc r =>
    let (_, tkHi) := powBounds S ((r.tNum * S) / r.tDen) (divCeil (r.tNum * S) r.tDen) certKBTail
    acc + r.W * tkHi) 0
  let lhs := certGammaNum * (certTailBR2Den - certTailBR2Num) *
    (certTailBR2Num * certTailBR1Den - certTailBR1Num * certTailBR2Den) *
    r1kLo * certVScale * S
  let rhs := certGammaDen * certTailBR2Den * certTailBR2Den * certTailBR1Den *
    (certNuCutHi * qDiffHi + radSumHi * certVRatio * S)
  decide (certRNum * certTailBR1Den < certTailBR1Num * certRDen) &&
  decide (certTailBR1Num * certTailBR2Den < certTailBR2Num * certTailBR1Den) &&
  decide (certTailBR2Num < certTailBR2Den) &&
  decide (certKCut ≤ certKBTail) &&
  kerOk &&
  decide (rhs ≤ lhs)

theorem certTailB_valid : checkTailB = true := by decide +kernel

end Korenblum68a
