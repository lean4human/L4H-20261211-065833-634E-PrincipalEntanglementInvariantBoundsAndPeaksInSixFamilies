import ConcreteLabels222
import FiniteWitnessChecks222_t3t4
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_222t3_eq_six : principalMinimum [2,2,2,3] = 6 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2] labels222 QuotientWitness.f222_t3 5
      (by decide) (by decide) FiniteChecks.f222_t3_rows_lt FiniteChecks.f222_t3_cols_lt
      FiniteChecks.f222_t3_inverse
  · have lower := principalMinimum_lower [2,2,2,3] 3 (by decide)
    have hvalue : [2,2,2,3].prod -
        ((∑ i : Fin [2,2,2,3].length, ([2,2,2,3].get i)^2) - ([2,2,2,3].length - 1)) = 6 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_222t4_eq_seven : principalMinimum [2,2,2,4] = 7 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2] labels222 QuotientWitness.f222_t4 4
      (by decide) (by decide) FiniteChecks.f222_t4_rows_lt FiniteChecks.f222_t4_cols_lt
      FiniteChecks.f222_t4_inverse
  · have lower := principalMinimum_lower [2,2,2,4] 3 (by decide)
    have hvalue : [2,2,2,4].prod -
        ((∑ i : Fin [2,2,2,4].length, ([2,2,2,4].get i)^2) - ([2,2,2,4].length - 1)) = 7 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
