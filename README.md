# lean-linear-programming

Lean 4 + mathlib formalization of the linear-programming side of the
paper "A Polynomial Method for Solving the Linear Programming Problem
and Systems of Linear Inequalities": LP forms and reductions, the
closed-form theory of the paper's algorithm over an arbitrary linearly
ordered field, and a **computable, operation-counted implementation**
with a proved polynomial bound.

Unlike the previous iteration of this development, no solver oracle is
assumed anywhere: the algorithm itself is implemented and its cost and
correctness are theorems.

## Layout

| File | Content |
|---|---|
| `LinearProgramming/Core.lean` | Field-generic core (`{K} [Field K] [LinearOrder K] [IsStrictOrderedRing K]`): Gram matrix `B Bᵀ` invertibility, projection `P_B` (solves the system, minimum norm, reduction (13)/(14)), the homogeneous candidate of eq. (11)/(12) and its sign analysis, the Lagrange system (5)–(11), the ray-argument Theorem. Instantiated at `ℝ` by `../proof` and at `ℚ` below. |
| `LinearProgramming/Cost.lean` | The cost model: `Counted α` — a value plus the number of field operations used to compute it. Only the four primitives `cAdd/cSub/cMul/cDiv` carry cost; counted dot product (`2k`), mat-vec (`2rk`), mat-mul (`2rsk`). |
| `LinearProgramming/Elimination.lean` | Counted Gauss–Jordan `cSolve` with row-interchange pivot search: sound (`cSolve_sound`), complete for invertible matrices (`cSolve_complete`), computes `M⁻¹ *ᵥ b` (`cSolve_val_inv`), and uses at most `2s³ + 3s² + s` operations (`cost_cSolve`). |
| `LinearProgramming/Algorithm.lean` | The end-to-end algorithm `solveNonneg`: Gram matrix, two Gauss–Jordan solves, candidate, sign check, ray step. Sound (`solveNonneg_sound`), complete whenever the paper's verification step succeeds (`solveNonneg_complete`), and **polynomial-time in the arithmetic model**: `cost_solveNonneg_poly : cost ≤ 24 (m + n)³` (explicit operation-count bound in `cost_solveNonneg`). |
| `LinearProgramming/Demo.lean` | Runnable `#eval` example over `ℚ`: solves `[[1, -1]] x = [1], x ≥ 0`, returning `x = (1, 0)` in exactly 28 field operations. |
| `LinearProgramming/Defs.lean`, `MinToMax.lean`, `SwapInequalities.lean`, `NonnegConstraint.lean`, `Equivalence.lean`, `RowOperations.lean`, `Reduction.lean` | The pre-existing LP form zoo and reduction pipeline over `ℝ` (general LP → standard form → reduced form), kept as the forms-and-reductions concern of the library. |

## Cost model

`cost` counts **field operations** (add, subtract, multiply, divide) —
the arithmetic-complexity model used by the paper's `O((mn)³)` claim.
Comparisons, swaps, and index bookkeeping are free, and bit-size growth
of rationals during elimination is not modeled: the bound is arithmetic
(field-operation) complexity, not Turing-machine time — the model behind
the paper's own operation count. The count is honest by construction: the only `Counted` constructors with nonzero cost are
the four scalar primitives, and every composite operation is assembled
from them.

## Build

```
lake build
```

Depends on mathlib (pinned `v4.27.0`) and the sibling
`../lean-linear-algebra-helpers` (used by the legacy `ℝ` reduction
pipeline only).
