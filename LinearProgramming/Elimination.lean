/-
Counted Gauss–Jordan elimination.

`cSolve M b` solves the square system `M y = b` by Gauss–Jordan
elimination with row-interchange pivot search (first nonzero pivot), in the `Counted` cost model: every
field operation is accounted for through the primitives of
`LinearProgramming.Cost`, and the total cost is at most
`2 s³ + 3 s² + s` operations (`cSolve_cost`).

Correctness interface:
* `cSolve_sound`  — if `cSolve` returns `some y` then `M *ᵥ y = b`;
* `cSolve_complete` — if `M` is invertible, `cSolve` returns `some y`;
* `cSolve_val_inv` — for invertible `M` the answer is `M⁻¹ *ᵥ b`.

Design: the state is the pair `(A, r)`; row operations preserve the
solution set of `A y = r` (`swap_system_iff`, `scale_system_iff`,
`elim_system_iff`, each stated for an arbitrary right-hand side so the
same lemmas serve the homogeneous system).  Termination returns `some`
only after a zero-cost runtime check `A = 1`, so soundness needs no
echelon invariant; completeness maintains the identity-columns invariant
`EchColsBelow` and turns a failed pivot search into a nonzero kernel
vector of `M`, contradicting invertibility.
-/
import LinearProgramming.Cost

open Matrix

namespace LinearProgramming

variable {K : Type*} [Field K] [DecidableEq K] {s : ℕ}

/-- Elimination state: working matrix and right-hand side. -/
structure ElimState (K : Type*) (s : ℕ) where
  A : Matrix (Fin s) (Fin s) K
  r : Fin s → K

namespace Elim

/-! ### Row operations -/

/-- Swap rows `k` and `j` (index bookkeeping, zero field operations). -/
def swapRows (S : ElimState K s) (k j : Fin s) : ElimState K s :=
  ⟨S.A.submatrix (Equiv.swap k j) id, S.r ∘ Equiv.swap k j⟩

/-- Divide row `k` (and the `k`-th rhs entry) by `p`: `s + 1` divisions. -/
def cScaleRow (S : ElimState K s) (k : Fin s) (p : K) :
    Counted (ElimState K s) :=
  (cVecOfFn fun j => cDiv (S.A k j) p).bind fun row =>
    (cDiv (S.r k) p).bind fun rk =>
      Counted.pure ⟨S.A.updateRow k row, Function.update S.r k rk⟩

/-- Subtract `S.A i k` times row `k` from row `i` (and rhs):
`2 (s + 1)` operations. -/
def cElimRow (S : ElimState K s) (k i : Fin s) : Counted (ElimState K s) :=
  (cVecOfFn fun j => (cMul (S.A i k) (S.A k j)).bind fun t =>
      cSub (S.A i j) t).bind fun row =>
    ((cMul (S.A i k) (S.r k)).bind fun t => cSub (S.r i) t).bind fun ri =>
      Counted.pure ⟨S.A.updateRow i row, Function.update S.r i ri⟩

/-- Eliminate column `k` from every row in `l` other than `k` itself. -/
def cElimRows (k : Fin s) : List (Fin s) → ElimState K s →
    Counted (ElimState K s)
  | [], S => Counted.pure S
  | i :: is, S =>
      if i = k then cElimRows k is S
      else (cElimRow S k i).bind (cElimRows k is)

/-- Find a pivot row for column `k`: the first `j ≥ k` with `A j k ≠ 0`.
Comparisons are not field operations, so the search is cost-free. -/
def findPivot (A : Matrix (Fin s) (Fin s) K) (k : Fin s) : Option (Fin s) :=
  (List.finRange s).find? fun j => decide (k ≤ j) && decide (A j k ≠ 0)

/-- One pivot step on column `k`: find a pivot, swap it into place,
normalize the pivot row, eliminate the column from all other rows. -/
def cPivotStep (S : ElimState K s) (k : Fin s) :
    Counted (Option (ElimState K s)) :=
  match findPivot S.A k with
  | none => Counted.pure none
  | some j =>
      let S₁ := swapRows S k j
      (cScaleRow S₁ k (S₁.A k k)).bind fun S₂ =>
        (cElimRows k (List.finRange s) S₂).bind fun S₃ =>
          Counted.pure (some S₃)

/-- The main loop, processing columns `k, k+1, …` with explicit fuel
(`fuel + k = s` at every call site). -/
def cElimAux : ℕ → ℕ → ElimState K s → Counted (Option (ElimState K s))
  | 0, _, S => Counted.pure (some S)
  | fuel + 1, k, S =>
      if h : k < s then
        (cPivotStep S ⟨k, h⟩).bind fun
          | none => Counted.pure none
          | some S' => cElimAux fuel (k + 1) S'
      else Counted.pure (some S)

end Elim

open Elim

/-- Counted Gauss–Jordan solver for the square system `M y = b`.
The final comparison `A = 1` is a zero-cost runtime check. -/
def cSolve (M : Matrix (Fin s) (Fin s) K) (b : Fin s → K) :
    Counted (Option (Fin s → K)) :=
  (cElimAux s 0 ⟨M, b⟩).bind fun
    | none => Counted.pure none
    | some S => Counted.pure (if S.A = 1 then some S.r else none)

namespace Elim

/-! ### Cost accounting -/

@[simp] theorem cost_cScaleRow (S : ElimState K s) (k : Fin s) (p : K) :
    (cScaleRow S k p).cost = s + 1 := by
  simp [cScaleRow]

@[simp] theorem cost_cElimRow (S : ElimState K s) (k i : Fin s) :
    (cElimRow S k i).cost = 2 * (s + 1) := by
  simp [cElimRow]
  ring

theorem cost_cElimRows (k : Fin s) (l : List (Fin s)) (S : ElimState K s) :
    (cElimRows k l S).cost ≤ l.length * (2 * (s + 1)) := by
  induction l generalizing S with
  | nil => simp [cElimRows]
  | cons i is ih =>
      rw [cElimRows]
      split
      · have hlen : is.length ≤ (i :: is).length := by
          rw [List.length_cons]; exact Nat.le_succ _
        exact (ih S).trans (Nat.mul_le_mul_right _ hlen)
      · rw [Counted.cost_bind, cost_cElimRow, List.length_cons]
        have heq : (is.length + 1) * (2 * (s + 1))
            = 2 * (s + 1) + is.length * (2 * (s + 1)) := by ring
        rw [heq]
        exact Nat.add_le_add_left (ih (cElimRow S k i).val) _

theorem cost_cPivotStep (S : ElimState K s) (k : Fin s) :
    (cPivotStep S k).cost ≤ 2 * s ^ 2 + 3 * s + 1 := by
  cases h : findPivot S.A k with
  | none => simp [cPivotStep, h]
  | some j =>
      have hle := cost_cElimRows k (List.finRange s)
        (cScaleRow (swapRows S k j) k ((swapRows S k j).A k k)).val
      rw [List.length_finRange] at hle
      simp only [cPivotStep, h, Counted.cost_bind, cost_cScaleRow,
        Counted.cost_pure, add_zero]
      calc s + 1 + (cElimRows k (List.finRange s)
              (cScaleRow (swapRows S k j) k ((swapRows S k j).A k k)).val).cost
          ≤ s + 1 + s * (2 * (s + 1)) := Nat.add_le_add_left hle _
        _ = 2 * s ^ 2 + 3 * s + 1 := by ring

theorem cost_cElimAux (fuel k : ℕ) (S : ElimState K s) :
    (cElimAux fuel k S).cost ≤ fuel * (2 * s ^ 2 + 3 * s + 1) := by
  induction fuel generalizing k S with
  | zero => simp [cElimAux]
  | succ fuel ih =>
      rw [cElimAux]
      split
      · next h =>
          rw [Counted.cost_bind]
          have h1 := cost_cPivotStep S ⟨k, h⟩
          cases hval : (cPivotStep S ⟨k, h⟩).val with
          | none =>
              simp only [Counted.cost_pure, add_zero]
              exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos fuel))
          | some S' =>
              calc (cPivotStep S ⟨k, h⟩).cost + (cElimAux fuel (k + 1) S').cost
                  ≤ (2 * s ^ 2 + 3 * s + 1) + fuel * (2 * s ^ 2 + 3 * s + 1) :=
                    Nat.add_le_add h1 (ih (k + 1) S')
                _ = (fuel + 1) * (2 * s ^ 2 + 3 * s + 1) := by ring
      · simp

/-- Gauss–Jordan uses at most `2 s³ + 3 s² + s` field operations. -/
theorem cost_cSolve (M : Matrix (Fin s) (Fin s) K) (b : Fin s → K) :
    (cSolve M b).cost ≤ 2 * s ^ 3 + 3 * s ^ 2 + s := by
  have h1 := cost_cElimAux (s := s) s 0 ⟨M, b⟩
  have h2 : s * (2 * s ^ 2 + 3 * s + 1) = 2 * s ^ 3 + 3 * s ^ 2 + s := by ring
  rw [cSolve, Counted.cost_bind]
  cases hval : (cElimAux s 0 (⟨M, b⟩ : ElimState K s)).val with
  | none => simpa using h1.trans (le_of_eq h2)
  | some S => simpa using h1.trans (le_of_eq h2)

/-! ### Row operations preserve the solution set

Each lemma is stated for an arbitrary right-hand side `r`, so it
specializes both to the actual state and (with `r = 0`) to the
homogeneous system used in the completeness argument. -/

theorem swap_system_iff (A : Matrix (Fin s) (Fin s) K) (r : Fin s → K)
    (σ : Equiv.Perm (Fin s)) (y : Fin s → K) :
    A.submatrix σ id *ᵥ y = r ∘ σ ↔ A *ᵥ y = r := by
  have key : A.submatrix σ id *ᵥ y = (A *ᵥ y) ∘ σ := rfl
  rw [key]
  constructor
  · intro h
    funext l
    simpa using congrFun h (σ.symm l)
  · intro h
    rw [h]

/-- Rows of a matrix–vector product, as dot products. -/
private theorem sys_helper_mulVec_apply (A : Matrix (Fin s) (Fin s) K)
    (y : Fin s → K) (l : Fin s) : (A *ᵥ y) l = A l ⬝ᵥ y := rfl

/-- Dividing a row by `p` divides its dot products by `p`. -/
private theorem sys_helper_div_dotProduct (v y : Fin s → K) (p : K) :
    (fun j => v j / p) ⬝ᵥ y = v ⬝ᵥ y / p := by
  simp [dotProduct, div_mul_eq_mul_div, Finset.sum_div]

theorem scale_system_iff (A : Matrix (Fin s) (Fin s) K) (r : Fin s → K)
    (k : Fin s) {p : K} (hp : p ≠ 0) (y : Fin s → K) :
    A.updateRow k (fun j => A k j / p) *ᵥ y
        = Function.update r k (r k / p) ↔ A *ᵥ y = r := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun l => ?_
  rw [sys_helper_mulVec_apply, sys_helper_mulVec_apply]
  rcases eq_or_ne l k with rfl | hlk
  · rw [Matrix.updateRow_self, Function.update_self, sys_helper_div_dotProduct]
    exact div_left_inj' hp
  · rw [Matrix.updateRow_ne hlk, Function.update_of_ne hlk]

theorem elim_system_iff (A : Matrix (Fin s) (Fin s) K) (r : Fin s → K)
    {k i : Fin s} (hik : i ≠ k) (f : K) (y : Fin s → K) :
    A.updateRow i (fun j => A i j - f * A k j) *ᵥ y
        = Function.update r i (r i - f * r k) ↔ A *ᵥ y = r := by
  have hrow : (fun j => A i j - f * A k j) ⬝ᵥ y
      = A i ⬝ᵥ y - f * (A k ⬝ᵥ y) := by
    simp [dotProduct, sub_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.mul_sum]
  constructor
  · intro h
    -- row k is untouched, so its equation transfers directly …
    have hk : A k ⬝ᵥ y = r k := by
      have hK := congrFun h k
      rwa [sys_helper_mulVec_apply, Matrix.updateRow_ne (Ne.symm hik),
        Function.update_of_ne (Ne.symm hik)] at hK
    -- … and adding `f` times it back recovers the equation of row i.
    funext l
    rw [sys_helper_mulVec_apply]
    have hL := congrFun h l
    rcases eq_or_ne l i with rfl | hli
    · rw [sys_helper_mulVec_apply, Matrix.updateRow_self, Function.update_self,
        hrow, hk] at hL
      exact sub_left_inj.mp hL
    · rwa [sys_helper_mulVec_apply, Matrix.updateRow_ne hli,
        Function.update_of_ne hli] at hL
  · intro h
    have hl : ∀ t, A t ⬝ᵥ y = r t := fun t => congrFun h t
    funext l
    rw [sys_helper_mulVec_apply]
    rcases eq_or_ne l i with rfl | hli
    · rw [Matrix.updateRow_self, Function.update_self, hrow, hl, hl]
    · rw [Matrix.updateRow_ne hli, Function.update_of_ne hli, hl]

/-- Value description of `cScaleRow`. -/
theorem val_cScaleRow (S : ElimState K s) (k : Fin s) (p : K) :
    (cScaleRow S k p).val
      = ⟨S.A.updateRow k (fun j => S.A k j / p),
         Function.update S.r k (S.r k / p)⟩ := by
  simp [cScaleRow]

/-- Value description of `cElimRow`. -/
theorem val_cElimRow (S : ElimState K s) (k i : Fin s) :
    (cElimRow S k i).val
      = ⟨S.A.updateRow i (fun j => S.A i j - S.A i k * S.A k j),
         Function.update S.r i (S.r i - S.A i k * S.r k)⟩ := by
  simp [cElimRow]

/-- The system-equivalence carried through the whole algorithm. -/
def SysIff (S T : ElimState K s) : Prop :=
  (∀ y, T.A *ᵥ y = T.r ↔ S.A *ᵥ y = S.r) ∧
  (∀ y, T.A *ᵥ y = 0 ↔ S.A *ᵥ y = 0)

theorem sysIff_refl (S : ElimState K s) : SysIff S S :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem sysIff_trans {S T U : ElimState K s} (h₁ : SysIff S T)
    (h₂ : SysIff T U) : SysIff S U :=
  ⟨fun y => (h₂.1 y).trans (h₁.1 y), fun y => (h₂.2 y).trans (h₁.2 y)⟩

theorem sysIff_swapRows (S : ElimState K s) (k j : Fin s) :
    SysIff S (swapRows S k j) := by
  refine ⟨fun y => swap_system_iff S.A S.r (Equiv.swap k j) y, fun y => ?_⟩
  have h := swap_system_iff S.A (0 : Fin s → K) (Equiv.swap k j) y
  have h0 : (0 : Fin s → K) ∘ ⇑(Equiv.swap k j) = 0 := rfl
  rw [h0] at h
  exact h

theorem sysIff_cScaleRow (S : ElimState K s) (k : Fin s) {p : K}
    (hp : p ≠ 0) : SysIff S (cScaleRow S k p).val := by
  rw [val_cScaleRow]
  refine ⟨fun y => scale_system_iff S.A S.r k hp y, fun y => ?_⟩
  have h := scale_system_iff S.A (0 : Fin s → K) k hp y
  have h0 : Function.update (0 : Fin s → K) k ((0 : Fin s → K) k / p) = 0 := by
    funext t
    simp [Function.update_apply]
  rw [h0] at h
  exact h

theorem sysIff_cElimRow (S : ElimState K s) {k i : Fin s} (hik : i ≠ k) :
    SysIff S (cElimRow S k i).val := by
  rw [val_cElimRow]
  refine ⟨fun y => elim_system_iff S.A S.r hik (S.A i k) y, fun y => ?_⟩
  have h := elim_system_iff S.A (0 : Fin s → K) hik (S.A i k) y
  have h0 : Function.update (0 : Fin s → K) i
      ((0 : Fin s → K) i - S.A i k * (0 : Fin s → K) k) = 0 := by
    funext t
    simp [Function.update_apply]
  rw [h0] at h
  exact h

theorem sysIff_cElimRows (k : Fin s) (l : List (Fin s))
    (S : ElimState K s) : SysIff S (cElimRows k l S).val := by
  induction l generalizing S with
  | nil => exact sysIff_refl S
  | cons i is ih =>
    simp only [cElimRows]
    split_ifs with hik
    · exact ih S
    · rw [Counted.val_bind]
      exact sysIff_trans (sysIff_cElimRow S hik) (ih _)

theorem sysIff_cPivotStep {S S' : ElimState K s} {k : Fin s}
    (h : (cPivotStep S k).val = some S') : SysIff S S' := by
  unfold cPivotStep at h
  split at h
  · exact absurd h (by simp)
  · next j hfp =>
    unfold findPivot at hfp
    have hpred := List.find?_some hfp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
    have hjk : S.A j k ≠ 0 := hpred.2
    have hkk : (swapRows S k j).A k k = S.A j k := by
      show S.A (Equiv.swap k j k) k = S.A j k
      rw [Equiv.swap_apply_left]
    have hnz : (swapRows S k j).A k k ≠ 0 := by rw [hkk]; exact hjk
    simp only [Counted.val_bind, Counted.val_pure, Option.some.injEq] at h
    subst h
    exact sysIff_trans (sysIff_swapRows S k j)
      (sysIff_trans (sysIff_cScaleRow (swapRows S k j) k hnz)
        (sysIff_cElimRows k (List.finRange s) _))

theorem sysIff_cElimAux {fuel k : ℕ} {S S' : ElimState K s}
    (h : (cElimAux fuel k S).val = some S') : SysIff S S' := by
  induction fuel generalizing k S with
  | zero =>
    simp only [cElimAux, Counted.val_pure, Option.some.injEq] at h
    subst h
    exact sysIff_refl S
  | succ fuel ih =>
    simp only [cElimAux] at h
    split at h
    · next hk =>
      simp only [Counted.val_bind] at h
      split at h
      · exact absurd h (by simp)
      · next S₁ hps =>
        exact sysIff_trans (sysIff_cPivotStep hps) (ih h)
    · next hk =>
      simp only [Counted.val_pure, Option.some.injEq] at h
      subst h
      exact sysIff_refl S

/-! ### Soundness -/

theorem cSolve_sound {M : Matrix (Fin s) (Fin s) K} {b y : Fin s → K}
    (h : (cSolve M b).val = some y) :
    M *ᵥ y = b ∧ ∀ z, M *ᵥ z = b → z = y := by
  unfold cSolve at h
  simp only [Counted.val_bind] at h
  split at h
  · exact absurd h (by simp)
  · next S hel =>
    simp only [Counted.val_pure] at h
    split_ifs at h with hA
    · rw [Option.some.injEq] at h
      subst h
      have hsys : SysIff ⟨M, b⟩ S := sysIff_cElimAux hel
      have key : ∀ z, M *ᵥ z = b ↔ z = S.r := by
        intro z
        have h1 : S.A *ᵥ z = S.r ↔ M *ᵥ z = b := hsys.1 z
        rw [← h1, hA, Matrix.one_mulVec]
      exact ⟨(key S.r).mpr rfl, fun z hz => (key z).mp hz⟩

/-! ### Completeness -/

/-- Columns `t` with `t < k` are the corresponding identity columns. -/
def EchColsBelow (k : ℕ) (A : Matrix (Fin s) (Fin s) K) : Prop :=
  ∀ t : Fin s, (t : ℕ) < k → ∀ i, A i t = if i = t then 1 else 0

theorem echColsBelow_zero (A : Matrix (Fin s) (Fin s) K) :
    EchColsBelow 0 A := fun t ht => absurd ht (Nat.not_lt_zero _)

theorem exists_kernel_of_findPivot_none {A : Matrix (Fin s) (Fin s) K}
    {k : Fin s} (hech : EchColsBelow k A) (h : findPivot A k = none) :
    ∃ y : Fin s → K, y ≠ 0 ∧ A *ᵥ y = 0 := by
  have hz : ∀ j : Fin s, k ≤ j → A j k = 0 := by
    intro j hj
    have hmem : ¬(decide (k ≤ j) && decide (A j k ≠ 0)) = true :=
      List.find?_eq_none.mp h j (List.mem_finRange j)
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_not] at hmem
    exact hmem hj
  refine ⟨fun t => if t = k then 1 else if (t : ℕ) < (k : ℕ) then -(A t k) else 0,
    fun hy0 => ?_, ?_⟩
  · have h1 := congrFun hy0 k
    simp only [Pi.zero_apply] at h1
    exact one_ne_zero h1
  · funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hterm : ∀ t : Fin s,
        A i t * (if t = k then 1 else if (t : ℕ) < (k : ℕ) then -(A t k) else 0)
          = (if t = k then A i k else 0)
            + (if t = i then (if (i : ℕ) < (k : ℕ) then -(A i k) else 0) else 0) := by
      intro t
      rcases eq_or_ne t k with rfl | htk
      · rw [if_pos rfl, if_pos rfl, mul_one]
        rcases eq_or_ne t i with rfl | hti
        · rw [if_pos rfl, if_neg (lt_irrefl _), add_zero]
        · rw [if_neg hti, add_zero]
      · rw [if_neg htk, if_neg htk, zero_add]
        by_cases hlt : (t : ℕ) < (k : ℕ)
        · rw [if_pos hlt]
          have hAit := hech t hlt i
          rcases eq_or_ne t i with rfl | hti
          · rw [if_pos rfl, if_pos hlt, hAit, if_pos rfl, one_mul]
          · rw [if_neg hti, hAit, if_neg (Ne.symm hti), zero_mul]
        · rw [if_neg hlt, mul_zero]
          rcases eq_or_ne t i with rfl | hti
          · rw [if_pos rfl, if_neg hlt]
          · rw [if_neg hti]
    rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ k (fun _ => A i k),
      Finset.sum_ite_eq' Finset.univ i
        (fun _ => if (i : ℕ) < (k : ℕ) then -(A i k) else 0),
      if_pos (Finset.mem_univ k), if_pos (Finset.mem_univ i)]
    by_cases hik : (i : ℕ) < (k : ℕ)
    · rw [if_pos hik, add_neg_cancel]
    · rw [if_neg hik, add_zero, hz i (Fin.le_def.mpr (not_lt.mp hik))]

/-- Entrywise description of `cElimRows` on a duplicate-free row list:
each listed row `i ≠ k` is updated exactly once, from the original state
(row `k` is never modified, and `Nodup` rules out aliasing). -/
private theorem cmp_helper_elimRows_val (k : Fin s) (l : List (Fin s))
    (hl : l.Nodup) (S : ElimState K s) (i j : Fin s) :
    ((cElimRows k l S).val).A i j
      = if i ∈ l ∧ i ≠ k then S.A i j - S.A i k * S.A k j else S.A i j := by
  induction l generalizing S with
  | nil => simp [cElimRows]
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hl).1
    have has : as.Nodup := (List.nodup_cons.mp hl).2
    by_cases hak : a = k
    · subst hak
      rw [cElimRows, if_pos rfl, ih has S]
      by_cases hia : i = a
      · simp [hia]
      · simp [List.mem_cons, hia]
    · rw [cElimRows, if_neg hak]
      simp only [Counted.val_bind]
      have hT : ((cElimRow S k a).val).A
          = S.A.updateRow a fun j' => S.A a j' - S.A a k * S.A k j' := by
        rw [val_cElimRow]
      rw [ih has _, hT]
      rcases eq_or_ne i a with rfl | hia
      · have hik : i ≠ k := hak
        rw [if_neg (fun hc => ha hc.1), if_pos ⟨List.mem_cons_self .., hik⟩,
          Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hia, Matrix.updateRow_ne (Ne.symm hak)]
        by_cases hi : i ∈ as ∧ i ≠ k
        · rw [if_pos hi, if_pos ⟨List.mem_cons_of_mem a hi.1, hi.2⟩]
        · rw [if_neg hi,
            if_neg (fun hc => hi ⟨(List.mem_cons.mp hc.1).resolve_left hia, hc.2⟩)]

theorem echColsBelow_cPivotStep {S S' : ElimState K s} {k : Fin s}
    (hech : EchColsBelow k S.A)
    (h : (cPivotStep S k).val = some S') :
    EchColsBelow (k + 1) S'.A := by
  cases hp : findPivot S.A k with
  | none => simp [cPivotStep, hp] at h
  | some j =>
      have hj : k ≤ j ∧ S.A j k ≠ 0 := by
        have h' : ((List.finRange s).find? fun j' =>
            decide (k ≤ j') && decide (S.A j' k ≠ 0)) = some j := hp
        have := List.find?_some h'
        simpa using this
      -- extract the step value
      simp only [cPivotStep, hp, Counted.val_bind, Counted.val_pure,
        Option.some.injEq] at h
      subst h
      -- the scaled state
      set S₂ := (cScaleRow (swapRows S k j) k ((swapRows S k j).A k k)).val with hS₂
      -- its matrix, entrywise
      have hA₂ : ∀ i t : Fin s, S₂.A i t
          = if i = k then S.A (Equiv.swap k j i) t / S.A j k
            else S.A (Equiv.swap k j i) t := by
        intro i t
        rw [hS₂, val_cScaleRow]
        rcases eq_or_ne i k with rfl | hik
        · simp [swapRows, Equiv.swap_apply_left]
        · simp [swapRows, hik]
      -- identity columns below k survive swap and scale
      have hech₂ : ∀ t : Fin s, (t : ℕ) < (k : ℕ) → ∀ i,
          S₂.A i t = if i = t then 1 else 0 := by
        intro t ht i
        have hkt : k ≠ t := fun hc => absurd ht (by rw [hc]; exact lt_irrefl _)
        have hjt : j ≠ t := fun hc => absurd ht
          (by rw [← hc]; exact not_lt.mpr (Fin.le_def.mp hj.1))
        rw [hA₂ i t]
        rcases eq_or_ne i k with rfl | hik
        · rw [if_pos rfl, Equiv.swap_apply_left, hech t ht j, if_neg hjt,
            zero_div, if_neg hkt]
        · rw [if_neg hik]
          rcases eq_or_ne i j with rfl | hij
          · rw [Equiv.swap_apply_right, hech t ht k, if_neg hkt, if_neg hjt]
          · rw [Equiv.swap_apply_of_ne_of_ne hik hij, hech t ht i]
      -- the pivot entry is 1 after scaling
      have hA₂kk : S₂.A k k = 1 := by
        rw [hA₂ k k, if_pos rfl, Equiv.swap_apply_left, div_self hj.2]
      -- the final state, entrywise
      have hA₃ : ∀ i t : Fin s,
          ((cElimRows k (List.finRange s) S₂).val).A i t
            = if i = k then S₂.A i t else S₂.A i t - S₂.A i k * S₂.A k t := by
        intro i t
        rw [cmp_helper_elimRows_val k _ (List.nodup_finRange s) S₂ i t]
        rcases eq_or_ne i k with rfl | hik
        · rw [if_neg (fun hc => hc.2 rfl), if_pos rfl]
        · rw [if_pos ⟨List.mem_finRange i, hik⟩, if_neg hik]
      -- conclude
      intro t ht i
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with htk | htk
      · -- t < k : the column is untouched by the elimination
        have hkt0 : S₂.A k t = 0 := by
          rw [hech₂ t htk k,
            if_neg (fun hc => absurd htk (by rw [← hc]; exact lt_irrefl _))]
        rw [hA₃ i t]
        rcases eq_or_ne i k with rfl | hik
        · rw [if_pos rfl]
          exact hech₂ t htk i
        · rw [if_neg hik, hkt0, mul_zero, sub_zero]
          exact hech₂ t htk i
      · -- t = k : the elimination creates the identity column
        have htk' : t = k := Fin.ext htk
        rw [hA₃ i t, htk']
        rcases eq_or_ne i k with rfl | hik
        · rw [if_pos rfl, hA₂kk, if_pos rfl]
        · rw [if_neg hik, hA₂kk, mul_one, sub_self, if_neg hik]

theorem cPivotStep_isSome_of_findPivot {S : ElimState K s} {k j : Fin s}
    (h : findPivot S.A k = some j) :
    ∃ S', (cPivotStep S k).val = some S' := by
  simp only [cPivotStep, h, Counted.val_bind, Counted.val_pure]
  exact ⟨_, rfl⟩

/-- Main loop invariant for completeness: if the current state is
equivalent to the input system, its first `k` columns are identity
columns, and the fuel is exact, the loop finishes on the identity. -/
private theorem cmp_helper_elimAux_complete {M : Matrix (Fin s) (Fin s) K}
    {b : Fin s → K} (hM : IsUnit M) :
    ∀ (fuel k : ℕ) (S : ElimState K s), fuel + k = s →
      SysIff ⟨M, b⟩ S → EchColsBelow k S.A →
      ∃ S', (cElimAux fuel k S).val = some S' ∧ S'.A = 1 := by
  intro fuel
  induction fuel with
  | zero =>
      intro k S hfk hsys hech
      refine ⟨S, rfl, ?_⟩
      have hks : k = s := by omega
      ext i t
      rw [hech t (by rw [hks]; exact t.isLt) i, Matrix.one_apply]
  | succ fuel ih =>
      intro k S hfk hsys hech
      have hk : k < s := by omega
      cases hp : findPivot S.A ⟨k, hk⟩ with
      | none =>
          exfalso
          obtain ⟨y, hy0, hker⟩ := exists_kernel_of_findPivot_none hech hp
          have hMy : M *ᵥ y = 0 := (hsys.2 y).mp hker
          have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hM
          exact hy0 (hinj (by rw [hMy, Matrix.mulVec_zero]))
      | some j =>
          obtain ⟨S₁, hstep⟩ := cPivotStep_isSome_of_findPivot hp
          obtain ⟨S', hval, hA⟩ := ih (k + 1) S₁ (by omega)
            (sysIff_trans hsys (sysIff_cPivotStep hstep))
            (echColsBelow_cPivotStep hech hstep)
          refine ⟨S', ?_, hA⟩
          simp only [cElimAux]
          rw [dif_pos hk]
          simp only [Counted.val_bind, hstep]
          exact hval

theorem cSolve_complete {M : Matrix (Fin s) (Fin s) K}
    (hM : IsUnit M) (b : Fin s → K) :
    ∃ y, (cSolve M b).val = some y := by
  obtain ⟨S', hval, hA⟩ := cmp_helper_elimAux_complete hM s 0 ⟨M, b⟩
    (by omega) (sysIff_refl _) (echColsBelow_zero _)
  refine ⟨S'.r, ?_⟩
  simp only [cSolve, Counted.val_bind, hval, Counted.val_pure, if_pos hA]

/-! ### The solved value -/

theorem cSolve_val_inv {M : Matrix (Fin s) (Fin s) K}
    (hM : IsUnit M) (b : Fin s → K) :
    (cSolve M b).val = some (M⁻¹ *ᵥ b) := by
  obtain ⟨y, hy⟩ := cSolve_complete hM b
  have hsol := (cSolve_sound hy).1
  have hinv : M⁻¹ *ᵥ (M *ᵥ y) = M⁻¹ *ᵥ b := congrArg (M⁻¹ *ᵥ ·) hsol
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
    Matrix.one_mulVec] at hinv
  rw [hy, hinv]

end Elim

end LinearProgramming
