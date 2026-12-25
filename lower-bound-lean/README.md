# Korenblum's Constant Lower Bound `C_68a >= 26377557 / 50000000`

Lean 4.36.0 (Mathlib commit `fc4f59e`) formalization proving that
`c = 26377557 / 50000000 = 0.52755114` is admissible for Korenblum's maximum
principle on the Bergman space `A^2(D)`, and hence `26377557 / 50000000 <= C_68a`.
Problem definition: <https://teorth.github.io/optimizationproblems/constants/68a.html>.

This improves the unstarred Palomar baseline `211/400 = 0.5275` (`[Hou2026-68a]`,
`Δ ≈ 5.11e-5`) and the starred baseline `0.527551*` (`[Tir2026-68a-v2]`,
`Δ ≈ 1.4e-7`) listed on `constants/68a.md`. Wikström (`arXiv:2611.39110`) proved
`0.52755*`.

## Main Theorems

- `Korenblum68a.korenblum_admissible_26377557_div_50000000`
- `Korenblum68a.korenblum_const_ge_26377557_div_50000000`

## Proof Outline

1. **Analytic framework (Wikström 2026, `arXiv:2611.39110`)**:
   - The Bergman `A^2(D)` Parseval identity, annular Hardy kernel inequality,
     chord-based circle estimate reduction, and hybrid finite-atom plus `[R, 1]`
     Lebesgue-tail moment duality criterion (`Theorem 5.1`) are from Wikström
     (2026); the Lean formalization of those base modules is reused under MIT
     license from Anders Houlberg's `C_68a` package (`aab6702`).
   - The annulus theta-function proof of the sharp circle contraction factor
     `beta_c(t) = (1 - sigma(t)) / (1 + sigma(t))` and its terminal-interval
     linear lower bound `1 - beta_c(t) >= gamma_R (1 - t)` on `[R, 1)` formalize
     Wikström (2026), Section 4, Lemma 4.2, and Lemma 6.1 (`ThetaProduct.lean`,
     `ThetaChord.lean`).
2. **Exact integer certificate (`CertData.lean`, `BlockSoundness.lean`)**:
   - Verified by `decide +kernel` at `c = 26377557 / 50000000`, `R = 99999 / 100000`
     (28 radial atoms, 726 kernel atoms in 21 chunks): direct checks on
     `0 <= k < 1560`, 95 degree-6 Bernstein blocks covering `[1560, 3286974]`
     (`A_k >= 0`), 68 degree-8 Bernstein blocks covering `[1560, 2230322]`
     (`B_k >= 0`), and analytic tails `k >= 3286975` (for `A_k`) and
     `k >= 2230322` (for `B_k`).

## Build

```sh
lake exe cache get
lake build
```

`Challenge.lean` contains two intentional `sorry` placeholders for `comparator`
verification and no local imports.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du and Anders Houlberg.
Reused base modules (`CircleShared.lean`, `Defs.lean`, `ElemTaylor.lean`, `HybridCriterion.lean`, `KernelIneq.lean`, `Parseval.lean`, `Sanity.lean`) are Copyright (c) 2026
Anders Houlberg, MIT License. See [`../LICENSE`](../LICENSE).
