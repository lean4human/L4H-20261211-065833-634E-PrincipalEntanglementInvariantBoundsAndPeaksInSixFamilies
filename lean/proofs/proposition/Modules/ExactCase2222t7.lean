import ConcreteLabels2222
import FiniteWitnessChecks2222_t7_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t7_eq_fiftyone : principalMinimum [2,2,2,2,7] = 51 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t7 9
      (by decide) (by decide) FiniteChecks.f2222_t7_rows_lt FiniteChecks.f2222_t7_cols_lt
      FiniteChecks.f2222_t7_inverse
  · have lower := principalMinimum_lower [2,2,2,2,7] 4 (by decide)
    have hvalue : [2,2,2,2,7].prod -
        ((∑ i : Fin [2,2,2,2,7].length, ([2,2,2,2,7].get i)^2) - ([2,2,2,2,7].length - 1)) =
          51 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
