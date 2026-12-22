import ConcreteLabels222
import FiniteWitnessChecks222_t5t7
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_222t5_eq_six : principalMinimum [2,2,2,5] = 6 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2] labels222 QuotientWitness.f222_t5 3
      (by decide) (by decide) FiniteChecks.f222_t5_rows_lt FiniteChecks.f222_t5_cols_lt
      FiniteChecks.f222_t5_inverse
  · have lower := principalMinimum_lower [2,2,2,5] 3 (by decide)
    have hvalue : [2,2,2,5].prod -
        ((∑ i : Fin [2,2,2,5].length, ([2,2,2,5].get i)^2) - ([2,2,2,5].length - 1)) = 6 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_222t6_eq_three : principalMinimum [2,2,2,6] = 3 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2] labels222 QuotientWitness.f222_t6 2
      (by decide) (by decide) FiniteChecks.f222_t6_rows_lt FiniteChecks.f222_t6_cols_lt
      FiniteChecks.f222_t6_inverse
  · have lower := principalMinimum_lower [2,2,2,6] 3 (by decide)
    have hvalue : [2,2,2,6].prod -
        ((∑ i : Fin [2,2,2,6].length, ([2,2,2,6].get i)^2) - ([2,2,2,6].length - 1)) = 3 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_222t7_eq_zero : principalMinimum [2,2,2,7] = 0 := by
  exact Nat.eq_zero_of_le_zero (principalMinimum_le_of_labelled_witness [2,2,2]
    labels222 QuotientWitness.f222_t7 1 (by decide) (by decide) FiniteChecks.f222_t7_rows_lt
    FiniteChecks.f222_t7_cols_lt FiniteChecks.f222_t7_inverse)

end PrincipalNullity
