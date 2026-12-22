import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators

namespace PrincipalNullity

abbrev Index (dimensions : List ℕ) := (i : Fin dimensions.length) → Fin (dimensions.get i)

abbrev Row (dimensions : List ℕ) :=
  Σ i : Fin dimensions.length, Fin (dimensions.get i) × Fin (dimensions.get i)

noncomputable def contraction (dimensions : List ℕ) (state : Index dimensions → ℂ) :
    (Index dimensions → ℂ) →ₗ[ℂ] (Row dimensions → ℂ) :=
  LinearMap.pi fun row : Row dimensions =>
    Finset.sum (Finset.univ : Finset (Index dimensions)) fun x =>
      if x row.1 = row.2.1 then
        state x • (LinearMap.proj (Function.update x row.1 row.2.2) :
          (Index dimensions → ℂ) →ₗ[ℂ] ℂ)
      else 0

noncomputable def principalNullity (dimensions : List ℕ) (state : Index dimensions → ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (contraction dimensions state))

noncomputable def principalMinimum (dimensions : List ℕ) : ℕ :=
  sInf (Set.range (principalNullity dimensions))

theorem contraction_apply (dimensions : List ℕ) (state vector : Index dimensions → ℂ)
    (row : Row dimensions) :
    contraction dimensions state vector row =
      ∑ x, if x row.1 = row.2.1 then state x * vector (Function.update x row.1 row.2.2) else 0 := by
  unfold contraction
  simp only [LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp

theorem contraction_diagonal_sum (dimensions : List ℕ) (state vector : Index dimensions → ℂ)
    (i : Fin dimensions.length) :
    (∑ a : Fin (dimensions.get i), contraction dimensions state vector ⟨i,a,a⟩) =
      ∑ x : Index dimensions, state x * vector x := by
  simp only [contraction_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x i)]
  · simp [Function.update_eq_self]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem card_index (dimensions : List ℕ) : Fintype.card (Index dimensions) = dimensions.prod := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← List.prod_ofFn, List.ofFn_get]

theorem card_row (dimensions : List ℕ) :
    Fintype.card (Row dimensions) = ∑ i : Fin dimensions.length, (dimensions.get i)^2 := by
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, pow_two]

end PrincipalNullity
