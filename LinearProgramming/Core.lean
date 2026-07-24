/-
The field-generic core of a formalization of

  "A Polynomial Method for Solving the Linear Programming Problem
   and Systems of Linear Inequalities"
  (L. Tretikov, M. Tretikov, A. Tretyakov)

Everything in this file is stated over an arbitrary linearly ordered field
`K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`); the paper repo
instantiates it at `ℝ`, and the computable algorithm in this repo
instantiates it at `ℚ`.

Setting: `B` is an `m × n` matrix over `K` with linearly independent rows
and `c : Fin m → K`.  The paper studies the problem of finding `x ≥ 0` with
`B *ᵥ x = c`, via:

* the Gram matrix `M = B * Bᵀ`, which is invertible (`isUnit_gram`);
* the projection `P_B = Bᵀ M⁻¹ c` of the origin onto `{x | B *ᵥ x = c}`,
  which solves the system (`mulVec_proj`), has minimal norm
  (`proj_norm_min`), and reduces the general problem to the homogeneous
  one, eqs. (13)–(14) (`mulVec_eq_iff_sub_proj`);
* the explicit homogeneous candidate `x̄* = Bᵀ M⁻¹ (B e) - e` of
  eq. (11)/(12), which always solves `B *ᵥ x̄* = 0` (`mulVec_candidate`,
  coordinate form `candidate_apply`);
* the fact that every solution of the Lagrange system (5)–(7) with `λ ≠ 1`
  is a multiple of that candidate (`lagrange_eq_smul_candidate`);
* the Theorem of the paper: if `Ker B` contains a strictly positive vector,
  then `{x | B *ᵥ x = c}` meets the nonnegative orthant
  (`exists_nonneg_solution`, ray argument), and the resulting sign-corrected
  verification step (`exists_nonneg_solution_of_candidate_neg`).

Two corrections surfaced by the formalization and recorded here as
theorems/hypotheses rather than glossed over:

1. The paper's Theorem literally hypothesizes only that `Ker B` intersects
   the nonnegative orthant; that literal statement is false
   (`B = ![![0, 1]]`, `c = ![-1]`: the kernel contains the ray
   `(t, 0), t ≥ 0`, yet `x₂ = -1` never meets the orthant).  What the
   paper's own proof uses is its standing assumption
   `x* ∈ int(Ker B ∩ ℝⁿ₊)`, i.e. a strictly positive kernel vector, and
   that is the hypothesis formalized here.
2. The paper's verification step (12) checks `x̄* ∈ ℝⁿ₊` for the `x̄*` of
   eq. (11); as printed this succeeds only when `x̄* = 0`, since the
   coordinate sum of `x̄*` equals `-‖x̄*‖²` (`one_dotProduct_candidate`,
   `candidate_nonneg_iff_zero`) — the factor `λ/(1-λ)` dropped between
   eqs. (11) and (12) can be negative.  The usable check is on `-x̄*`,
   the orthogonal projection of `e` onto `Ker B`
   (`exists_nonneg_solution_of_candidate_neg`).

Out of scope (analytic/algorithmic prose of the paper): existence and
interiority of a minimizer for problem (4), the derivation of eq. (5) via
the Lagrange multiplier theorem (eq. (5) is taken as a hypothesis), the
`λ ≠ 1` perturbation remark, and all operation-count claims.
-/
import Mathlib

open Matrix

namespace LinearProgramming

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m n : ℕ} (B : Matrix (Fin m) (Fin n) K) (c : Fin m → K)

/-! ### The Gram matrix `M = B * Bᵀ` -/

/-- If the rows of `B` are linearly independent, the Gram matrix `B * Bᵀ`
is invertible.  (Paper: "матрица `M` невырождена".) -/
theorem isUnit_gram (hB : LinearIndependent K B.row) : IsUnit (B * Bᵀ) := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun a b hab ↦ ?_
  have hker : ∀ y, (B * Bᵀ) *ᵥ y = 0 → y = 0 := by
    intro y hy
    -- `0 = y ⬝ᵥ (B Bᵀ) y = ‖y ᵥ* B‖²`, so `y ᵥ* B = 0`.
    have hself : (y ᵥ* B) ⬝ᵥ (y ᵥ* B) = 0 :=
      calc (y ᵥ* B) ⬝ᵥ (y ᵥ* B)
          = y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
            rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose,
              Matrix.dotProduct_mulVec]
        _ = 0 := by rw [hy, dotProduct_zero]
    have hvB : y ᵥ* B = 0 := dotProduct_self_eq_zero.mp hself
    -- rows independent ⇒ `vecMul` injective ⇒ `y = 0`.
    exact Matrix.vecMul_injective_iff.mpr hB
      (show y ᵥ* B = 0 ᵥ* B by rw [hvB, Matrix.zero_vecMul])
  have : (B * Bᵀ) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
  exact sub_eq_zero.mp (hker _ this)

/-- The determinant form of `isUnit_gram`, used to cancel `M` with `M⁻¹`. -/
theorem isUnit_gram_det (hB : LinearIndependent K B.row) :
    IsUnit (B * Bᵀ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram B hB)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Vectors of the form `Bᵀ y` (the row space) are orthogonal to `Ker B`. -/
theorem transpose_mulVec_dotProduct {y : Fin m → K} {z : Fin n → K}
    (hz : B *ᵥ z = 0) : (Bᵀ *ᵥ y) ⬝ᵥ z = 0 := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hz, dotProduct_zero]

/-! ### The projection `P_B` onto the affine solution set -/

/-- `P_B = Bᵀ (B Bᵀ)⁻¹ c`, the orthogonal projection of the origin onto
`{x | B *ᵥ x = c}`. -/
noncomputable def proj : Fin n → K := Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ c)

/-- `P_B` solves the system: `B *ᵥ P_B = c`. -/
theorem mulVec_proj (hB : LinearIndependent K B.row) : B *ᵥ proj B c = c := by
  rw [proj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_gram_det B hB), Matrix.one_mulVec]

/-- Equations (13)/(14) of the paper: translating by `P_B` turns the
inhomogeneous system into the homogeneous one. -/
theorem mulVec_eq_iff_sub_proj (hB : LinearIndependent K B.row)
    (x : Fin n → K) : B *ᵥ x = c ↔ B *ᵥ (x - proj B c) = 0 := by
  rw [Matrix.mulVec_sub, mulVec_proj B c hB, sub_eq_zero]

/-- Any solution differs from `P_B` by an element of the kernel, and `P_B`
(which lies in the row space) is orthogonal to that element; hence `P_B`
is the minimum-norm solution.  (Paper: `P_B` is the projection of `0`.) -/
theorem proj_norm_min (hB : LinearIndependent K B.row)
    {x : Fin n → K} (hx : B *ᵥ x = c) :
    proj B c ⬝ᵥ proj B c ≤ x ⬝ᵥ x := by
  have hdk : B *ᵥ (x - proj B c) = 0 := by
    rw [Matrix.mulVec_sub, hx, mulVec_proj B c hB, sub_self]
  have horth : proj B c ⬝ᵥ (x - proj B c) = 0 :=
    transpose_mulVec_dotProduct B hdk
  have hdd : 0 ≤ (x - proj B c) ⬝ᵥ (x - proj B c) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  calc proj B c ⬝ᵥ proj B c
      ≤ proj B c ⬝ᵥ proj B c + (x - proj B c) ⬝ᵥ (x - proj B c) :=
        le_add_of_nonneg_right hdd
    _ = x ⬝ᵥ x := by
        have hx' : x = proj B c + (x - proj B c) := by abel
        conv_rhs => rw [hx']
        rw [add_dotProduct, dotProduct_add, dotProduct_add,
          dotProduct_comm (x - proj B c) (proj B c), horth]
        ring

/-! ### The homogeneous candidate of eq. (11)/(12)

The all-ones vector `e` of the paper is `(1 : Fin n → K)`, and `B *ᵥ 1`
is the vector of row sums — the paper's `b̃`. -/

/-- The candidate `x̄* = Bᵀ M⁻¹ b̃ - e` of eq. (11)/(12). -/
noncomputable def candidate : Fin n → K :=
  Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K))) - 1

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Coordinate form of the candidate, matching the paper's displayed
eq. (11)/(12): `x̄*ᵢ = ⟨M⁻¹ b̃, b̄ᵢ⟩ - 1`, where `Bᵀ i` is the `i`-th
column `b̄ᵢ` of `B`. -/
theorem candidate_apply (i : Fin n) :
    candidate B i
      = ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K))) ⬝ᵥ (Bᵀ i) - 1 := by
  simp only [candidate, Pi.sub_apply, Pi.one_apply, Matrix.mulVec,
    dotProduct_comm]

/-- The candidate always solves the homogeneous system: `B *ᵥ x̄* = 0`. -/
theorem mulVec_candidate (hB : LinearIndependent K B.row) :
    B *ᵥ candidate B = 0 := by
  rw [candidate, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_gram_det B hB), Matrix.one_mulVec,
    sub_self]

/-- The coordinate sum of the candidate is `-‖x̄*‖²`: writing
`e = -x̄* + Bᵀ M⁻¹ b̃` splits `e ⬝ᵥ x̄*` into a kernel part and a row-space
part, and the row-space part vanishes by `transpose_mulVec_dotProduct`. -/
theorem one_dotProduct_candidate (hB : LinearIndependent K B.row) :
    (1 : Fin n → K) ⬝ᵥ candidate B = -(candidate B ⬝ᵥ candidate B) := by
  have hP : (Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K)))) ⬝ᵥ candidate B
      = 0 := transpose_mulVec_dotProduct B (mulVec_candidate B hB)
  have h1 : (1 : Fin n → K)
      = -candidate B + Bᵀ *ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K))) := by
    simp only [candidate]
    abel
  rw [h1, add_dotProduct, neg_dotProduct, hP, add_zero]

/-- The paper's verification step (12) as printed — is `x̄* ∈ ℝⁿ₊`? —
can only succeed in the degenerate case `x̄* = 0`, because the coordinate
sum of `x̄*` is `-‖x̄*‖²`.  (The paper drops the possibly negative factor
`λ/(1-λ)` between eqs. (11) and (12); the usable check is on `-x̄*`, see
`exists_nonneg_solution_of_candidate_neg`.) -/
theorem candidate_nonneg_iff_zero (hB : LinearIndependent K B.row) :
    (∀ i, 0 ≤ candidate B i) ↔ candidate B = 0 := by
  refine ⟨fun h ↦ ?_, fun h i ↦ by simp [h]⟩
  have hge : 0 ≤ (1 : Fin n → K) ⬝ᵥ candidate B := by
    simp only [dotProduct, Pi.one_apply, one_mul]
    exact Finset.sum_nonneg fun i _ ↦ h i
  have hle : 0 ≤ candidate B ⬝ᵥ candidate B := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  exact dotProduct_self_eq_zero.mp <|
    le_antisymm
      (neg_nonneg.mp (hge.trans_eq (one_dotProduct_candidate B hB))) hle

/-! ### The Lagrange system (5)–(7) forces the candidate

Equation (5) of the paper in vector form reads `x = Bᵀ λ̃ + λ (x - e)`.
Together with the constraint `B *ᵥ x = 0` and `λ ≠ 1` it determines both
`λ̃` (eq. (10)) and `x` (eq. (11)): the paper's closed-form formula loses
no stationary points. -/

theorem lagrange_eq_smul_candidate (hB : LinearIndependent K B.row)
    {x : Fin n → K} {lam : K} {lamv : Fin m → K}
    (h₅ : x = Bᵀ *ᵥ lamv + lam • (x - 1))
    (h₀ : B *ᵥ x = 0) (hlam : lam ≠ 1) :
    lamv = lam • ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K))) ∧
    x = (lam / (1 - lam)) • candidate B := by
  -- eq. (6): `(1 - λ) x = Bᵀ λ̃ - λ e`
  have key := congrArg (fun z ↦ z - lam • x) h₅
  simp only [smul_sub] at key
  have h₆ : (1 - lam) • x = Bᵀ *ᵥ lamv - lam • (1 : Fin n → K) := by
    rw [sub_smul, one_smul, key]
    abel
  -- apply `B`, eq. (9): `M λ̃ = λ b̃`
  have h₉ : (B * Bᵀ) *ᵥ lamv = lam • (B *ᵥ (1 : Fin n → K)) := by
    have happ := congrArg (B *ᵥ ·) h₆
    simp only [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      h₀, smul_zero] at happ
    exact sub_eq_zero.mp happ.symm
  -- eq. (10): `λ̃ = λ M⁻¹ b̃`
  have h₁₀ : lamv = lam • ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (1 : Fin n → K))) := by
    have := congrArg ((B * Bᵀ)⁻¹ *ᵥ ·) h₉
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_gram_det B hB),
      Matrix.one_mulVec, Matrix.mulVec_smul] using this
  refine ⟨h₁₀, ?_⟩
  -- substitute back: `(1 - λ) x = λ x̄*`, hence eq. (11)
  have hsub : (1 - lam) • x = lam • candidate B := by
    rw [h₆, h₁₀]
    simp only [candidate, Matrix.mulVec_smul, smul_sub]
  have hne : (1 : K) - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlam)
  calc x = (1 - lam)⁻¹ • ((1 - lam) • x) := (inv_smul_smul₀ hne x).symm
    _ = (1 - lam)⁻¹ • (lam • candidate B) := by rw [hsub]
    _ = (lam / (1 - lam)) • candidate B := by
        rw [smul_smul, mul_comm, ← div_eq_mul_inv]

/-! ### The Theorem of the paper -/

/-- **Ray argument** (proof of the paper's Theorem, eq. (13)–(14)):
if the kernel of `B` contains a strictly positive vector `x*` and
`B *ᵥ x = c` has any solution `x₀`, then it has a nonnegative solution —
the ray `x₀ + α x*` enters the orthant for `α` large. -/
theorem exists_nonneg_solution_of_solution
    {x₀ xs : Fin n → K}
    (h₀ : B *ᵥ x₀ = c) (hker : B *ᵥ xs = 0) (hpos : ∀ i, 0 < xs i) :
    ∃ x, B *ᵥ x = c ∧ ∀ i, 0 ≤ x i := by
  obtain ⟨α, hα⟩ : ∃ α : K, ∀ i, -x₀ i / xs i ≤ α :=
    Finite.exists_le fun i ↦ -x₀ i / xs i
  refine ⟨x₀ + α • xs, ?_, fun i ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, h₀, hker, smul_zero, add_zero]
  · have h : -x₀ i ≤ α * xs i := (div_le_iff₀ (hpos i)).mp (hα i)
    have happ : (x₀ + α • xs) i = x₀ i + α * xs i := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [happ]
    linarith

/-- **The Theorem of the paper**, with the particular solution supplied by
the projection `P_B`: if the rows of `B` are linearly independent and
`Ker B` contains a strictly positive vector, then `B *ᵥ x = c` has a
nonnegative solution.

The hypothesis is the paper's standing assumption
`x* ∈ int(Ker B ∩ ℝⁿ₊)`; the paper's Theorem as literally printed (mere
intersection of `Ker B` with `ℝⁿ₊`) is false — see the file header. -/
theorem exists_nonneg_solution (hB : LinearIndependent K B.row)
    (hpos : ∃ xs, B *ᵥ xs = 0 ∧ ∀ i, 0 < xs i) :
    ∃ x, B *ᵥ x = c ∧ ∀ i, 0 ≤ x i := by
  obtain ⟨xs, hker, hp⟩ := hpos
  exact exists_nonneg_solution_of_solution B c (mulVec_proj B c hB) hker hp

/-- The sign-corrected verification step, connecting the computed
candidate of eq. (11) to the Theorem: if every coordinate of `x̄*` is
strictly negative — i.e. `-x̄*`, the orthogonal projection of `e` onto
`Ker B`, is strictly positive — then the general system has a nonnegative
solution. -/
theorem exists_nonneg_solution_of_candidate_neg
    (hB : LinearIndependent K B.row) (h : ∀ i, candidate B i < 0) :
    ∃ x, B *ᵥ x = c ∧ ∀ i, 0 ≤ x i :=
  exists_nonneg_solution B c hB
    ⟨-candidate B,
      by rw [Matrix.mulVec_neg, mulVec_candidate B hB, neg_zero],
      fun i ↦ by simpa using h i⟩

end LinearProgramming
