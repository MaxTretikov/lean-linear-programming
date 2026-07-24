/-
The operation-counting cost model.

`Counted α` is a value together with the number of *field operations*
(additions, subtractions, multiplications, divisions) performed to compute
it.  The only constructors with nonzero cost are the four primitives
`cAdd`, `cSub`, `cMul`, `cDiv` — every composite is built from them, so the
`cost` field is an honest operation count, not an assertion.

Comparisons, copying and index bookkeeping are not field operations and
cost 0, matching the arithmetic-complexity model of the paper.
-/
import Mathlib

open Matrix

namespace LinearProgramming

/-- A value together with the number of field operations used to compute it. -/
structure Counted (α : Type*) where
  val : α
  cost : ℕ

namespace Counted

variable {α β : Type*}

/-- Cost-free wrapper. -/
def pure (a : α) : Counted α := ⟨a, 0⟩

/-- Sequencing adds costs. -/
def bind (x : Counted α) (f : α → Counted β) : Counted β :=
  let y := f x.val
  ⟨y.val, x.cost + y.cost⟩

instance : Monad Counted where
  pure := pure
  bind := bind

@[simp] theorem val_pure (a : α) : (pure a).val = a := rfl
@[simp] theorem cost_pure (a : α) : (pure a).cost = 0 := rfl
@[simp] theorem val_bind (x : Counted α) (f : α → Counted β) :
    (x.bind f).val = (f x.val).val := rfl
@[simp] theorem cost_bind (x : Counted α) (f : α → Counted β) :
    (x.bind f).cost = x.cost + (f x.val).cost := rfl

end Counted

/-- Sequence a `Fin`-indexed family of counted computations into a counted
vector; the cost is the sum of the componentwise costs. -/
def cVecOfFn {α : Type*} : {k : ℕ} → ((i : Fin k) → Counted α) → Counted (Fin k → α)
  | 0, _ => Counted.pure ![]
  | _ + 1, f =>
      (f 0).bind fun a =>
        (cVecOfFn (fun i => f i.succ)).bind fun t => Counted.pure (Fin.cons a t)

@[simp] theorem val_cVecOfFn {α : Type*} : ∀ {k : ℕ} (f : (i : Fin k) → Counted α),
    (cVecOfFn f).val = fun i => (f i).val
  | 0, f => by
      funext i; exact absurd i.2 (by simp)
  | k + 1, f => by
      funext i
      simp only [cVecOfFn, Counted.val_bind, Counted.val_pure]
      rw [val_cVecOfFn (fun i => f i.succ)]
      exact Fin.cases (by simp) (fun j => by simp) i

@[simp] theorem cost_cVecOfFn {α : Type*} : ∀ {k : ℕ} (f : (i : Fin k) → Counted α),
    (cVecOfFn f).cost = ∑ i, (f i).cost
  | 0, f => by simp [cVecOfFn]
  | k + 1, f => by
      simp [cVecOfFn, cost_cVecOfFn (fun i => f i.succ), Fin.sum_univ_succ]

/-- Sequence a matrix of counted computations. -/
def cMatOfFn {α : Type*} {r k : ℕ} (f : (i : Fin r) → (j : Fin k) → Counted α) :
    Counted (Matrix (Fin r) (Fin k) α) :=
  let t := cVecOfFn fun i => cVecOfFn fun j => f i j
  ⟨Matrix.of t.val, t.cost⟩

@[simp] theorem val_cMatOfFn {α : Type*} {r k : ℕ}
    (f : (i : Fin r) → (j : Fin k) → Counted α) :
    (cMatOfFn f).val = Matrix.of fun i j => (f i j).val := by
  ext i j
  simp [cMatOfFn]

@[simp] theorem cost_cMatOfFn {α : Type*} {r k : ℕ}
    (f : (i : Fin r) → (j : Fin k) → Counted α) :
    (cMatOfFn f).cost = ∑ i, ∑ j, (f i j).cost := by
  simp [cMatOfFn]

variable {K : Type*} [Field K]

/-! ### Counted primitives — the only sources of cost -/

/-- Counted addition: one field operation. -/
def cAdd (a b : K) : Counted K := ⟨a + b, 1⟩

/-- Counted subtraction: one field operation. -/
def cSub (a b : K) : Counted K := ⟨a - b, 1⟩

/-- Counted multiplication: one field operation. -/
def cMul (a b : K) : Counted K := ⟨a * b, 1⟩

/-- Counted division: one field operation. -/
def cDiv (a b : K) : Counted K := ⟨a / b, 1⟩

@[simp] theorem val_cAdd (a b : K) : (cAdd a b).val = a + b := rfl
@[simp] theorem cost_cAdd (a b : K) : (cAdd a b).cost = 1 := rfl
@[simp] theorem val_cSub (a b : K) : (cSub a b).val = a - b := rfl
@[simp] theorem cost_cSub (a b : K) : (cSub a b).cost = 1 := rfl
@[simp] theorem val_cMul (a b : K) : (cMul a b).val = a * b := rfl
@[simp] theorem cost_cMul (a b : K) : (cMul a b).cost = 1 := rfl
@[simp] theorem val_cDiv (a b : K) : (cDiv a b).val = a / b := rfl
@[simp] theorem cost_cDiv (a b : K) : (cDiv a b).cost = 1 := rfl

/-! ### Counted vector and matrix operations -/

/-- Counted dot product, by structural recursion on the dimension:
`k` multiplications and `k` additions. -/
def cDot : {k : ℕ} → (Fin k → K) → (Fin k → K) → Counted K
  | 0, _, _ => Counted.pure 0
  | _ + 1, v, w =>
      (cDot (Fin.tail v) (Fin.tail w)).bind fun s =>
        (cMul (v 0) (w 0)).bind fun p => cAdd s p

@[simp] theorem val_cDot : ∀ {k : ℕ} (v w : Fin k → K),
    (cDot v w).val = v ⬝ᵥ w
  | 0, v, w => by simp [cDot, dotProduct]
  | k + 1, v, w => by
      simp [cDot, val_cDot (Fin.tail v) (Fin.tail w),
        dotProduct, Fin.sum_univ_succ, Fin.tail]
      ring

@[simp] theorem cost_cDot : ∀ {k : ℕ} (v w : Fin k → K),
    (cDot v w).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, v, w => by
      simp [cDot, cost_cDot (Fin.tail v) (Fin.tail w)]
      ring

/-- Counted matrix–vector product: `r` counted dot products,
`2 r k` operations. -/
def cMulVec {r k : ℕ} (A : Matrix (Fin r) (Fin k) K) (v : Fin k → K) :
    Counted (Fin r → K) :=
  cVecOfFn fun i => cDot (A i) v

@[simp] theorem val_cMulVec {r k : ℕ} (A : Matrix (Fin r) (Fin k) K)
    (v : Fin k → K) : (cMulVec A v).val = A *ᵥ v := by
  funext i; simp [cMulVec, Matrix.mulVec]

@[simp] theorem cost_cMulVec {r k : ℕ} (A : Matrix (Fin r) (Fin k) K)
    (v : Fin k → K) : (cMulVec A v).cost = r * (2 * k) := by
  simp [cMulVec, Finset.sum_const, Finset.card_univ]

/-- Counted matrix–matrix product: `r s` counted dot products,
`2 r s k` operations. -/
def cMatMul {r k s : ℕ} (A : Matrix (Fin r) (Fin k) K)
    (B : Matrix (Fin k) (Fin s) K) : Counted (Matrix (Fin r) (Fin s) K) :=
  cMatOfFn fun i j => cDot (A i) fun t => B t j

@[simp] theorem val_cMatMul {r k s : ℕ} (A : Matrix (Fin r) (Fin k) K)
    (B : Matrix (Fin k) (Fin s) K) : (cMatMul A B).val = A * B := by
  ext i j
  simp [cMatMul, Matrix.mul_apply, dotProduct]

@[simp] theorem cost_cMatMul {r k s : ℕ} (A : Matrix (Fin r) (Fin k) K)
    (B : Matrix (Fin k) (Fin s) K) :
    (cMatMul A B).cost = r * s * (2 * k) := by
  simp [cMatMul, Finset.sum_const, Finset.card_univ]
  ring

end LinearProgramming
