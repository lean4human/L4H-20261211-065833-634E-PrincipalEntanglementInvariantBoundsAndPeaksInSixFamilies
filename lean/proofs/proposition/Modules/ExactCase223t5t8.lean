import ConcreteLabels223
import FiniteWitnessChecks223_t5t8
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_223t5_eq_twentyone : principalMinimum [2,2,3,5] = 21 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t5 7
      (by decide) (by decide) FiniteChecks.f223_t5_rows_lt FiniteChecks.f223_t5_cols_lt
      FiniteChecks.f223_t5_inverse
  · have lower := principalMinimum_lower [2,2,3,5] 3 (by decide)
    have hvalue : [2,2,3,5].prod -
        ((∑ i : Fin [2,2,3,5].length, ([2,2,3,5].get i)^2) - ([2,2,3,5].length - 1)) =
          21 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_223t6_eq_twentytwo : principalMinimum [2,2,3,6] = 22 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t6 6
      (by decide) (by decide) FiniteChecks.f223_t6_rows_lt FiniteChecks.f223_t6_cols_lt
      FiniteChecks.f223_t6_inverse
  · have lower := principalMinimum_lower [2,2,3,6] 3 (by decide)
    have hvalue : [2,2,3,6].prod -
        ((∑ i : Fin [2,2,3,6].length, ([2,2,3,6].get i)^2) - ([2,2,3,6].length - 1)) =
          22 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_223t7_eq_twentyone : principalMinimum [2,2,3,7] = 21 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t7 5
      (by decide) (by decide) FiniteChecks.f223_t7_rows_lt FiniteChecks.f223_t7_cols_lt
      FiniteChecks.f223_t7_inverse
  · have lower := principalMinimum_lower [2,2,3,7] 3 (by decide)
    have hvalue : [2,2,3,7].prod -
        ((∑ i : Fin [2,2,3,7].length, ([2,2,3,7].get i)^2) - ([2,2,3,7].length - 1)) =
          21 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_223t8_eq_eighteen : principalMinimum [2,2,3,8] = 18 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t8 4
      (by decide) (by decide) FiniteChecks.f223_t8_rows_lt FiniteChecks.f223_t8_cols_lt
      FiniteChecks.f223_t8_inverse
  · have lower := principalMinimum_lower [2,2,3,8] 3 (by decide)
    have hvalue : [2,2,3,8].prod -
        ((∑ i : Fin [2,2,3,8].length, ([2,2,3,8].get i)^2) - ([2,2,3,8].length - 1)) =
          18 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
