/-
The algorithm is computable: a worked example over `ℚ`.

`B = [[1, -1]]`, `c = [1]`.  The candidate of eq. (11)/(12) is
`x̄* = (-1, -1) < 0`, so the verification step passes, and the algorithm
walks the ray from the projection `P_B = (1/2, -1/2)` in the direction
`-x̄* = (1, 1)` to the nonnegative solution `x = (1, 0)` — spending
exactly 28 field operations.

Run with `lake env lean LinearProgramming/Demo.lean` (the `#eval`s
print) or `#eval` interactively.
-/
import LinearProgramming.Algorithm

namespace LinearProgramming.Demo

def B : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, -1]]
def c : Fin 1 → ℚ := ![1]

-- The computed solution: expected `some [1, 0]`.
#eval (solveNonneg B c).val.map (fun x => (List.ofFn x))

-- The exact number of field operations spent: expected `28`.
#eval (solveNonneg B c).cost

-- The bound of `cost_solveNonneg_poly` for this instance: `24·3³ = 648`.
#eval 24 * (1 + 2) ^ 3

end LinearProgramming.Demo
