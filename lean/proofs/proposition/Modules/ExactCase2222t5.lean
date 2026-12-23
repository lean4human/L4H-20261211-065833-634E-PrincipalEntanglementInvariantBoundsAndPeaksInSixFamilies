import ConcreteLabels2222
import FiniteWitnessChecks2222_t5_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t5_eq_fortythree : principalMinimum [2,2,2,2,5] = 43 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t5 11
      (by decide) (by decide) FiniteChecks.f2222_t5_rows_lt FiniteChecks.f2222_t5_cols_lt
      FiniteChecks.f2222_t5_inverse
  · have lower := principalMinimum_lower [2,2,2,2,5] 4 (by decide)
    have hvalue : [2,2,2,2,5].prod -
        ((∑ i : Fin [2,2,2,2,5].length, ([2,2,2,2,5].get i)^2) - ([2,2,2,2,5].length - 1)) =
          43 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
