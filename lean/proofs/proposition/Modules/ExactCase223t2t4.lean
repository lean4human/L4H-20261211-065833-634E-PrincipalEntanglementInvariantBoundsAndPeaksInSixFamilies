import ConcreteLabels223
import FiniteWitnessChecks223_t2t4
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_223t2_eq_six : principalMinimum [2,2,3,2] = 6 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t2 10
      (by decide) (by decide) FiniteChecks.f223_t2_rows_lt FiniteChecks.f223_t2_cols_lt
      FiniteChecks.f223_t2_inverse
  · have lower := principalMinimum_lower [2,2,3,2] 3 (by decide)
    have hvalue : [2,2,3,2].prod -
        ((∑ i : Fin [2,2,3,2].length, ([2,2,3,2].get i)^2) - ([2,2,3,2].length - 1)) =
          6 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_223t3_eq_thirteen : principalMinimum [2,2,3,3] = 13 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t3 9
      (by decide) (by decide) FiniteChecks.f223_t3_rows_lt FiniteChecks.f223_t3_cols_lt
      FiniteChecks.f223_t3_inverse
  · have lower := principalMinimum_lower [2,2,3,3] 3 (by decide)
    have hvalue : [2,2,3,3].prod -
        ((∑ i : Fin [2,2,3,3].length, ([2,2,3,3].get i)^2) - ([2,2,3,3].length - 1)) =
          13 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_223t4_eq_eighteen : principalMinimum [2,2,3,4] = 18 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t4 8
      (by decide) (by decide) FiniteChecks.f223_t4_rows_lt FiniteChecks.f223_t4_cols_lt
      FiniteChecks.f223_t4_inverse
  · have lower := principalMinimum_lower [2,2,3,4] 3 (by decide)
    have hvalue : [2,2,3,4].prod -
        ((∑ i : Fin [2,2,3,4].length, ([2,2,3,4].get i)^2) - ([2,2,3,4].length - 1)) =
          18 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
