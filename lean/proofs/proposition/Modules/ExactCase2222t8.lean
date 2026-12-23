import ConcreteLabels2222
import FiniteWitnessChecks2222_t8_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t8_eq_fiftytwo : principalMinimum [2,2,2,2,8] = 52 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t8 8
      (by decide) (by decide) FiniteChecks.f2222_t8_rows_lt FiniteChecks.f2222_t8_cols_lt
      FiniteChecks.f2222_t8_inverse
  · have lower := principalMinimum_lower [2,2,2,2,8] 4 (by decide)
    have hvalue : [2,2,2,2,8].prod -
        ((∑ i : Fin [2,2,2,2,8].length, ([2,2,2,2,8].get i)^2) - ([2,2,2,2,8].length - 1)) =
          52 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
