/-
Copyright (c) 2024. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Linear programming: forms, reductions, and the counted solver

This file re-exports the library.

## LP forms and reductions (over ℝ)

* `StandardFormLP`, `GeneralLP` — LP form definitions
* `general_to_standard_form_equivalence` — form equivalences
* `ReducedForm`, `fullRowRank`, `rowReduceStandardForm`, `fullReduction`
  — row reduction to reduced form

## The paper's algorithm (over any linearly ordered field)

* `Core` — the closed-form theory: Gram matrix invertibility, the
  projection `P_B`, the homogeneous candidate of eq. (11)/(12), the
  Lagrange system, and the ray argument
* `Cost` — the operation-counting model `Counted` (field operations)
* `Elimination` — counted Gauss–Jordan: `cSolve`, sound, complete, and
  within `2 s³ + 3 s² + s` operations
* `Algorithm` — the end-to-end computable algorithm `solveNonneg` with
  the explicit polynomial bound `cost ≤ 24 (m + n)³`
-/

import LinearProgramming.Defs
import LinearProgramming.MinToMax
import LinearProgramming.SwapInequalities
import LinearProgramming.NonnegConstraint
import LinearProgramming.Equivalence
import LinearProgramming.RowOperations
import LinearProgramming.Reduction
import LinearProgramming.Core
import LinearProgramming.Cost
import LinearProgramming.Elimination
import LinearProgramming.Algorithm
