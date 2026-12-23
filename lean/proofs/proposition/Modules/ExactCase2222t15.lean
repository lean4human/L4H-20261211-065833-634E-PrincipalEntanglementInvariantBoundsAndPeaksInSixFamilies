import ConcreteLabels2222
import FiniteWitnessChecks2222_t15_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t15_eq_three : principalMinimum [2,2,2,2,15] = 3 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t15 1
      (by decide) (by decide) FiniteChecks.f2222_t15_rows_lt FiniteChecks.f2222_t15_cols_lt
      FiniteChecks.f2222_t15_inverse
  · have lower := principalMinimum_lower [2,2,2,2,15] 4 (by decide)
    have hvalue : [2,2,2,2,15].prod -
        ((∑ i : Fin [2,2,2,2,15].length, ([2,2,2,2,15].get i)^2) - ([2,2,2,2,15].length - 1)) =
          3 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
