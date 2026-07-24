# lean-linear-programming

Lean formalization of a strongly polynomial feasibility method for linear programming,
including reduction to standard/reduced form, cone construction, and complexity bounds.

## Preprocessing and assumption removal

The algorithmic method assumes (i) the constraint equations are linearly independent and
(ii) the cone defined by the homogeneous constraints has a strict interior point in the
nonnegative orthant. Strict interior is **not** assumed for the original system; relative
interior is the right notion there. The preprocessing pipeline formalizes these assumptions,
removes inactive coordinates, and only then proves strict interior for the reduced cone.

1) Row-basis reduction (constraint independence)
- Replace the constraint matrix by a row-basis matrix with the same row span.
- This preserves the feasible cone while guaranteeing linear independence of rows.
- Formalized via `rowBasisMat` and `preRowBasis`, with the independence lemma
  `preMatrix_constraintsIndependent` in `ninth/proof/Proof/Preprocess.lean`.

2) Facial reduction by active coordinates (strict interior)
- A coordinate `i` is active if there exists a feasible cone point with `y_i >= 1`.
- We determine active coordinates by running a strongly polynomial feasibility solver
  on the cone system augmented with `y_i >= 1` (`coneIneqWithLowerBound`).
- Inactive coordinates are provably zero on every feasible point, so we project to the
  active coordinates using `reduceMatrix` without changing feasibility.
- The reduced cone admits a strict interior point (all coordinates strictly positive),
  proved in `exists_strict_interior_of_active` and lifted to the preprocessed system by
  `preMatrix_exists_strict_interior`. For the original cone, relative interior lemmas
  are used instead; strict interior only appears **after** active-coordinate reduction.

3) Polynomial cost bounds
- The preprocessing interface `FeasibilityPreprocessor` in
  `LinearProgramming/Preprocess.lean` records soundness, completeness, and explicit
  polynomial cost bounds for both running time and output size.
- The combined preprocess+solve pipeline has a formal polynomial cost bound and
  preserves feasibility (`preprocessSolve_sound` / `preprocessSolve_complete`).

With these steps, the inputs to the cone-construction algorithm satisfy the method
assumptions by construction, so correctness and complexity theorems apply without
additional hypotheses.
