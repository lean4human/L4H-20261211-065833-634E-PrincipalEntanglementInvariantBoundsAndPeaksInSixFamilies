import ConcreteLabels2222
import FiniteWitnessChecks2222_t9_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t9_eq_fiftyone : principalMinimum [2,2,2,2,9] = 51 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t9 7
      (by decide) (by decide) FiniteChecks.f2222_t9_rows_lt FiniteChecks.f2222_t9_cols_lt
      FiniteChecks.f2222_t9_inverse
  · have lower := principalMinimum_lower [2,2,2,2,9] 4 (by decide)
    have hvalue : [2,2,2,2,9].prod -
        ((∑ i : Fin [2,2,2,2,9].length, ([2,2,2,2,9].get i)^2) - ([2,2,2,2,9].length - 1)) =
          51 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
