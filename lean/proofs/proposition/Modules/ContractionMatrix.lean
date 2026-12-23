import PrincipalContraction

open scoped BigOperators Matrix

namespace PrincipalNullity

def contractionEntry (dimensions : List ℕ) (state : Index dimensions → ℤ)
    (row : Row dimensions) (y : Index dimensions) : ℤ :=
  if y row.1 = row.2.2 then state (Function.update y row.1 row.2.1) else 0

def contractionMatrix (dimensions : List ℕ) (state : Index dimensions → ℤ) :
    Matrix (Row dimensions) (Index dimensions) ℤ :=
  fun row y => contractionEntry dimensions state row y

theorem contractionMatrix_apply (dimensions : List ℕ) (state : Index dimensions → ℤ)
    (row : Row dimensions) (y : Index dimensions) :
    contractionMatrix dimensions state row y =
      if y row.1 = row.2.2 then state (Function.update y row.1 row.2.1) else 0 := rfl

theorem contraction_single_apply (dimensions : List ℕ) (state : Index dimensions → ℤ)
    (row : Row dimensions) (y : Index dimensions) (c : ℂ) :
    contraction dimensions (fun x => (state x : ℂ)) (Pi.single y c : Index dimensions → ℂ) row =
      (c : ℂ) * (contractionMatrix dimensions state row y : ℂ) := by
  classical
  rw [contraction_apply]
  let i := row.1
  let a := row.2.1
  let b := row.2.2
  let x₀ := Function.update y i a
  have uniq (x : Index dimensions) (hxa : x i = a) (hxy : Function.update x i b = y) :
      x = x₀ := by
    apply Function.eq_update_iff.mpr
    refine ⟨hxa, ?_⟩
    intro j hj
    have h := congrFun hxy j
    rwa [Function.update_of_ne hj] at h
  rw [Finset.sum_eq_single x₀]
  · have hxa : x₀ i = a := Function.update_self _ _ _
    rw [ite_eq_left hxa]
    by_cases hy : y i = b
    · have hxy : Function.update x₀ i b = y := by
        apply Function.update_eq_iff.mpr
        refine ⟨hy.symm, ?_⟩
        intro j hj
        exact Function.update_of_ne hj _ _
      change (state x₀ : ℂ) * (Pi.single y c : Index dimensions → ℂ) (Function.update x₀ i b) = _
      rw [hxy, Pi.single_eq_same]
      rw [contractionMatrix_apply, ite_eq_left hy]
      exact mul_comm _ _
    · have hxy : Function.update x₀ i b ≠ y := fun h =>
        hy ((congrFun h i).symm.trans (Function.update_self _ _ _))
      change (state x₀ : ℂ) * (Pi.single y c : Index dimensions → ℂ) (Function.update x₀ i b) = _
      rw [Pi.single_eq_of_ne hxy, contractionMatrix_apply, ite_eq_right hy, Int.cast_zero, mul_zero, mul_zero]
  · intro x _ hx
    by_cases hxa : x i = a
    · rw [ite_eq_left hxa]
      have hxy : Function.update x i b ≠ y := fun h => hx (uniq x hxa h)
      change (state x : ℂ) * (Pi.single y c : Index dimensions → ℂ) (Function.update x i b) = 0
      rw [Pi.single_eq_of_ne hxy, mul_zero]
    · rw [ite_eq_right hxa]
  · simp

theorem contraction_eq_matrix_map (dimensions : List ℕ) (state : Index dimensions → ℤ) :
    contraction dimensions (fun x => (state x : ℂ)) =
      ((contractionMatrix dimensions state).map (fun x : ℤ => (x : ℂ))).mulVecLin := by
  classical
  apply LinearMap.pi_ext
  intro y c
  funext row
  rw [contraction_single_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single]
  simp only [Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply, Matrix.map_apply, mul_comm]

end PrincipalNullity
