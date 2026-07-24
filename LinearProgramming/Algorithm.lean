/-
The paper's algorithm, end to end, in the counted cost model.

`solveNonneg B c` attempts to produce a nonnegative solution of
`B *ᵥ x = c`:

1. form the Gram matrix `M = B Bᵀ` and the row-sum vector `b̃ = B e`;
2. solve `M y = b̃` by counted Gauss–Jordan and form the homogeneous
   candidate `x̄* = Bᵀ y − e` of eq. (11)/(12);
3. run the (sign-corrected) verification step: check `x̄* < 0`
   coordinatewise, i.e. `−x̄* > 0` — a strictly positive kernel vector;
4. if the check passes, solve `M z = c`, form the projection
   `P_B = Bᵀ z`, and walk the ray `P_B + α (−x̄*)` far enough
   (`α = max(0, maxᵢ P_i / x̄*_i)`) to enter the nonnegative orthant.

Everything is computable (e.g. over `K = ℚ`), and every field operation
is accounted: `cost_solveNonneg` gives an explicit cubic bound, so the
method is a polynomial-time (arithmetic-complexity) algorithm —
`cost_solveNonneg_poly : cost ≤ 24 (m + n)³`.

`solveNonneg_sound` shows any returned vector is a certified solution;
`solveNonneg_complete` shows the algorithm answers whenever the paper's
verification step succeeds (the candidate is strictly negative).
-/
import LinearProgramming.Core
import LinearProgramming.Elimination

open Matrix

namespace LinearProgramming

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] {m n : ℕ}

/-- One ray step: `α` dominating `0` and every `q i`. -/
def rayCoeff (q : Fin n → K) : K :=
  (List.finRange n).foldl (fun a i => max a (q i)) 0

/-- The initial value is dominated by a `max`-fold. -/
theorem alg_helper_le_foldl_max {α : Type*} [LinearOrder α] {ι : Type*}
    (q : ι → α) (l : List ι) :
    ∀ a : α, a ≤ l.foldl (fun b i => max b (q i)) a := by
  induction l with
  | nil => intro a; exact le_rfl
  | cons i is ih =>
      intro a
      rw [List.foldl_cons]
      exact le_trans (le_max_left a (q i)) (ih (max a (q i)))

/-- Every listed value is dominated by a `max`-fold. -/
theorem alg_helper_le_foldl_max_of_mem {α : Type*} [LinearOrder α] {ι : Type*}
    (q : ι → α) (l : List ι) :
    ∀ (a : α) (i : ι), i ∈ l → q i ≤ l.foldl (fun b j => max b (q j)) a := by
  induction l with
  | nil => intro a i hi; simp at hi
  | cons j js ih =>
      intro a i hi
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hi with rfl | hmem
      · exact le_trans (le_max_right a (q i)) (alg_helper_le_foldl_max q js _)
      · exact ih _ i hmem

theorem rayCoeff_nonneg (q : Fin n → K) : 0 ≤ rayCoeff q :=
  alg_helper_le_foldl_max q (List.finRange n) 0

theorem le_rayCoeff (q : Fin n → K) (i : Fin n) : q i ≤ rayCoeff q :=
  alg_helper_le_foldl_max_of_mem q (List.finRange n) 0 i (List.mem_finRange i)

/-- The paper's algorithm in the counted cost model.  Returns
`some x` with `B *ᵥ x = c` and `x ≥ 0` when the verification step (12)
(sign-corrected) succeeds, `none` otherwise. -/
def solveNonneg (B : Matrix (Fin m) (Fin n) K) (c : Fin m → K) :
    Counted (Option (Fin n → K)) :=
  (cMatMul B Bᵀ).bind fun M =>
  (cMulVec B (1 : Fin n → K)).bind fun bt =>
  (cSolve M bt).bind fun
    | none => Counted.pure none
    | some y =>
      (cMulVec Bᵀ y).bind fun w =>
      (cVecOfFn fun i => cSub (w i) 1).bind fun xbar =>
      if ∀ i, xbar i < 0 then
        (cSolve M c).bind fun
          | none => Counted.pure none
          | some z =>
            (cMulVec Bᵀ z).bind fun P =>
            (cVecOfFn fun i => cDiv (P i) (xbar i)).bind fun q =>
            (cVecOfFn fun i =>
                (cMul (rayCoeff q) (xbar i)).bind fun t =>
                  cSub (P i) t).bind fun x =>
            Counted.pure (some x)
      else Counted.pure none

/-! ### Operation count -/

/-- Explicit operation count for the full algorithm. -/
theorem cost_solveNonneg (B : Matrix (Fin m) (Fin n) K) (c : Fin m → K) :
    (solveNonneg B c).cost
      ≤ 4 * m ^ 3 + 2 * m ^ 2 * n + 6 * m ^ 2 + 6 * m * n + 2 * m + 4 * n := by
  -- Sum the pieces: Gram 2m²n; b̃ 2mn; two Gauss–Jordan solves
  -- 2(2m³+3m²+m); candidate 2mn + n; projection 2mn; ratios n;
  -- ray step 2n.  All branches cost no more.
  have h1 : (cSolve (B * Bᵀ) (B *ᵥ (1 : Fin n → K))).cost
      ≤ 2 * m ^ 3 + 3 * m ^ 2 + m := Elim.cost_cSolve _ _
  have h2 : (cSolve (B * Bᵀ) c).cost ≤ 2 * m ^ 3 + 3 * m ^ 2 + m :=
    Elim.cost_cSolve _ _
  simp only [solveNonneg, Counted.cost_bind, cost_cMatMul, cost_cMulVec,
    val_cMatMul, val_cMulVec]
  cases hval : (cSolve (B * Bᵀ) (B *ᵥ (1 : Fin n → K))).val with
  | none =>
      simp only [Counted.cost_pure, add_zero]
      linarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2), Nat.zero_le (m * n),
              Nat.zero_le m, Nat.zero_le n, Nat.zero_le (m ^ 2 * n)]
  | some y =>
      simp only [Counted.cost_bind, cost_cMulVec, val_cMulVec, cost_cVecOfFn,
        val_cVecOfFn, cost_cSub, val_cSub, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      split_ifs with hguard
      · simp only [Counted.cost_bind]
        cases hval2 : (cSolve (B * Bᵀ) c).val with
        | none =>
            simp only [Counted.cost_pure, add_zero]
            linarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2), Nat.zero_le (m * n),
                  Nat.zero_le m, Nat.zero_le n, Nat.zero_le (m ^ 2 * n)]
        | some z =>
            simp only [Counted.cost_bind, Counted.val_bind, cost_cMulVec,
              val_cMulVec, cost_cVecOfFn, val_cVecOfFn, cost_cDiv, val_cDiv,
              cost_cMul, val_cMul, cost_cSub, val_cSub, Counted.cost_pure,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, add_zero]
            linarith
      · simp only [Counted.cost_pure, add_zero]
        linarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2), Nat.zero_le (m * n),
            Nat.zero_le m, Nat.zero_le n, Nat.zero_le (m ^ 2 * n)]

/-- The algorithm is polynomial-time in the arithmetic model: at most
`24 (m + n)³` field operations. -/
theorem cost_solveNonneg_poly (B : Matrix (Fin m) (Fin n) K)
    (c : Fin m → K) :
    (solveNonneg B c).cost ≤ 24 * (m + n) ^ 3 := by
  -- from `cost_solveNonneg` by `nlinarith` / monotonicity of powers.
  refine (cost_solveNonneg B c).trans ?_
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
  · have hm : m = 0 := by omega
    have hn : n = 0 := by omega
    subst hm; subst hn
    norm_num
  · have hm : m ≤ m + n := Nat.le_add_right m n
    have hn : n ≤ m + n := Nat.le_add_left n m
    have e1 : m ^ 3 ≤ (m + n) ^ 3 := Nat.pow_le_pow_left hm 3
    have e2 : m ^ 2 * n ≤ (m + n) ^ 3 := by
      calc m ^ 2 * n ≤ (m + n) ^ 2 * (m + n) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hn
        _ = (m + n) ^ 3 := by ring
    have e3 : m ^ 2 ≤ (m + n) ^ 3 := by
      calc m ^ 2 ≤ (m + n) ^ 2 := Nat.pow_le_pow_left hm 2
        _ ≤ (m + n) ^ 3 := Nat.pow_le_pow_right hpos (by norm_num)
    have e4 : m * n ≤ (m + n) ^ 3 := by
      calc m * n ≤ (m + n) * (m + n) := Nat.mul_le_mul hm hn
        _ = (m + n) ^ 2 := by ring
        _ ≤ (m + n) ^ 3 := Nat.pow_le_pow_right hpos (by norm_num)
    have e5 : m ≤ (m + n) ^ 3 := hm.trans (Nat.le_self_pow (by norm_num) _)
    have e6 : n ≤ (m + n) ^ 3 := hn.trans (Nat.le_self_pow (by norm_num) _)
    linarith

/-! ### Correctness -/

/-- Soundness: an answer is a certified nonnegative solution. -/
theorem solveNonneg_sound {B : Matrix (Fin m) (Fin n) K}
    {c : Fin m → K} (hB : LinearIndependent K B.row) {x : Fin n → K}
    (h : (solveNonneg B c).val = some x) :
    B *ᵥ x = c ∧ ∀ i, 0 ≤ x i := by
  have hM : IsUnit (B * Bᵀ) := isUnit_gram B hB
  have hcand : ∀ i : Fin n,
      (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K)))) i - 1 = candidate B i := by
    intro i
    simp [candidate]
  have hproj : ∀ i : Fin n,
      (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ c)) i = proj B c i := fun _ => rfl
  simp only [solveNonneg, Counted.val_bind, val_cMatMul, val_cMulVec,
    val_cVecOfFn, val_cSub, Elim.cSolve_val_inv hM, hcand] at h
  split_ifs at h with hguard
  · simp only [Counted.val_bind, val_cMulVec, val_cVecOfFn, val_cSub,
      val_cDiv, val_cMul, Counted.val_pure, Elim.cSolve_val_inv hM,
      hproj, Option.some.injEq] at h
    obtain rfl := h
    set α := rayCoeff (fun i => proj B c i / candidate B i) with hα
    refine ⟨?_, ?_⟩
    · have hxfun : (fun i => proj B c i - α * candidate B i)
          = proj B c - α • candidate B := by
        funext i
        simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hxfun, Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_proj B c hB,
        mulVec_candidate B hB, smul_zero, sub_zero]
    · intro i
      show 0 ≤ proj B c i - α * candidate B i
      have hneg : candidate B i < 0 := hguard i
      have hle : proj B c i / candidate B i ≤ α := by
        rw [hα]
        exact le_rayCoeff (fun j => proj B c j / candidate B j) i
      have hmul : α * candidate B i
          ≤ proj B c i / candidate B i * candidate B i :=
        mul_le_mul_of_nonpos_right hle hneg.le
      rw [div_mul_cancel₀ _ (ne_of_lt hneg)] at hmul
      linarith
  · simp at h

/-- Completeness: whenever the paper's (sign-corrected) verification
step succeeds — the candidate is strictly negative — the algorithm
produces an answer. -/
theorem solveNonneg_complete {B : Matrix (Fin m) (Fin n) K}
    {c : Fin m → K} (hB : LinearIndependent K B.row)
    (h : ∀ i, candidate B i < 0) :
    ∃ x, (solveNonneg B c).val = some x := by
  have hM : IsUnit (B * Bᵀ) := isUnit_gram B hB
  have hcand : ∀ i : Fin n,
      (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K)))) i - 1 = candidate B i := by
    intro i
    simp [candidate]
  simp only [solveNonneg, Counted.val_bind, val_cMatMul, val_cMulVec,
    val_cVecOfFn, val_cSub, Elim.cSolve_val_inv hM, hcand]
  rw [if_pos h]
  simp only [Counted.val_bind, val_cMulVec, val_cVecOfFn, val_cSub, val_cDiv,
    val_cMul, Counted.val_pure, Elim.cSolve_val_inv hM]
  exact ⟨_, rfl⟩

end LinearProgramming
