# Korenblum's Constant Lower Bound `C_68a >= 26377557 / 50000000`

Lean 4.36.0 (`Mathlib v4.36.0`) formalization proving that
`c = 26377557 / 50000000 = 0.52755114` is admissible for Korenblum's maximum
principle on the Bergman space `A^2(D)`, and hence `26377557 / 50000000 <= C_68a`.
Problem definition: <https://teorth.github.io/optimizationproblems/constants/68a.html>.

## Main Theorems

- `Korenblum68a.korenblum_admissible_26377557_div_50000000`
- `Korenblum68a.korenblum_const_ge_26377557_div_50000000`

## Proof Outline

The proof combines:

1. Bergman `A^2(D)` Parseval identity, annular Hardy kernel inequality, chord-based
   circle estimate reduction, and hybrid finite-atom plus `[R, 1]` Lebesgue-tail
   moment duality (reused under MIT license from Anders Houlberg's `C_68a`
   formalization).
2. An elementary annulus theta-function proof of the sharp circle contraction
   factor `beta_c(t) = (1 - sigma(t)) / (1 + sigma(t))` and its terminal-interval
   linear lower bound `1 - beta_c(t) >= gamma_R (1 - t)` on `[R, 1)`.
3. A flat pure-`Nat`/`Int` certificate (`c = 26377557 / 50000000`, `R = 99999 / 100000`,
   28 radial atoms, 726 kernel atoms in 21 chunks) verified by `decide +kernel`:
   direct checks on `0 <= k < 1560`, 95 degree-6 Bernstein blocks covering
   `[1560, 3286974]` (`A_k >= 0`), 68 degree-8 Bernstein blocks covering
   `[1560, 2230322]` (`B_k >= 0`), and analytic tails `k >= 3286975` and
   `k >= 2230322`.

## Build

```sh
lake exe cache get
lake build
```

`Solution.lean` compiles with zero `sorry`, zero `native_decide`, zero `Float`,
and standard axioms `[propext, Classical.choice, Quot.sound]`. `Challenge.lean`
contains two intentional `sorry` placeholders for `comparator` verification and
no local imports.

## AI Assistance

Prepared with AI assistance.

## License

Copyright (c) 2026 G. Du.
Reused base modules (`CircleShared.lean`, `Defs.lean`, `ElemTaylor.lean`, `HybridCriterion.lean`, `KernelIneq.lean`, `Parseval.lean`, `Sanity.lean`) are Copyright (c) 2026
Anders Houlberg, MIT License. See `LICENSE`.
