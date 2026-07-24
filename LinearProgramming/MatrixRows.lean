import LinearProgramming.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fin.Embedding

/-!
  MatrixRows.lean

  Shared definitions and lemmas about converting matrices to row lists
  and constraint independence.
-/

noncomputable section

open Matrix BigOperators
open scoped BigOperators RealInnerProductSpace

variable {p : ℕ}

/-! ## Matrix Row Utilities -/

variable {q : ℕ}

def matrixRowVec (B : Mat q p) (i : Fin q) : Vec p :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin p)).symm (fun j => B i j)

def matrixRows (B : Mat q p) : List (Vec p) :=
  List.ofFn (matrixRowVec B)

/-! ## Kernel Predicate -/

def inKernel (v : Vec p) (bs : List (Vec p)) : Prop :=
  ∀ b ∈ bs, inner (𝕜 := ℝ) b v = 0

/-! ## Constraint Independence -/

/-- Constraints are linearly independent (paper assumption, used for kernel dimension). -/
def ConstraintsIndependent (bs : List (Vec p)) : Prop :=
  LinearIndependent ℝ (fun i : Fin bs.length => bs.get i)

/-! ## Constraint Independence from Full Row Rank -/

lemma constraintsIndependent_matrixRows_of_fullRowRank (B : Mat q p)
    (h : fullRowRank B) : ConstraintsIndependent (matrixRows B) := by
  classical
  let e : Vec p ≃L[ℝ] (Fin p → ℝ) := (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin p))
  have hli_row : LinearIndependent ℝ (fun i : Fin q => (fun j => B i j)) := by
    simpa [Matrix.row] using h
  have hker : LinearMap.ker e.symm.toLinearEquiv.toLinearMap = ⊥ := by
    simpa using (LinearMap.ker_eq_bot_of_injective e.symm.injective)
  have hli_f : LinearIndependent ℝ (fun i : Fin q => matrixRowVec B i) := by
    have hli_map := hli_row.map' e.symm.toLinearEquiv.toLinearMap hker
    simpa [matrixRowVec, e] using hli_map
  have hlen : (matrixRows B).length = q := by
    simp [matrixRows]
  let fcast : Fin (matrixRows B).length → Fin q := fun i => Fin.cast hlen i
  have hcast_inj : Function.Injective fcast := by
    intro a b h
    apply Fin.ext
    have hval := congrArg (fun x : Fin q => (x : Nat)) h
    simpa using hval
  have hli_cast : LinearIndependent ℝ (fun i : Fin (matrixRows B).length =>
      matrixRowVec B (fcast i)) := by
    simpa [Function.comp, fcast] using hli_f.comp fcast hcast_inj
  have hget :
      ∀ i : Fin (matrixRows B).length,
        (matrixRows B).get i = matrixRowVec B (fcast i) := by
    intro i
    cases i with
    | mk i hi =>
        have hcast : fcast ⟨i, hi⟩ = ⟨i, by simpa [matrixRows] using hi⟩ := by
          apply Fin.ext
          simp [fcast, hlen, matrixRows]
        simp [matrixRows, List.get_eq_getElem, hcast]
  have hfunc :
      (fun i : Fin (matrixRows B).length => (matrixRows B)[i.1]'i.2) =
        fun i => matrixRowVec B (fcast i) := by
    funext i
    simpa [List.get_eq_getElem] using hget i
  unfold ConstraintsIndependent
  simpa [List.get_eq_getElem, hfunc] using hli_cast

lemma constraintsIndependent_matrixRows_rowBasisMat (B : Mat q p) :
    ConstraintsIndependent (matrixRows (rowBasisMat B)) := by
  exact constraintsIndependent_matrixRows_of_fullRowRank (B := rowBasisMat B)
    (rowBasisMat_fullRowRank (B := B))

end
