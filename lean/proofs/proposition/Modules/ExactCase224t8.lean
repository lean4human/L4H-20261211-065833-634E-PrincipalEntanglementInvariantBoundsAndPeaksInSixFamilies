import ConcreteLabels224
import FiniteWitnessChecks224_t8_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t8_eq_fortythree : principalMinimum [2,2,4,8] = 43 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t8 8
      (by decide) (by decide) FiniteChecks.f224_t8_rows_lt FiniteChecks.f224_t8_cols_lt
      FiniteChecks.f224_t8_inverse
  · have lower := principalMinimum_lower [2,2,4,8] 3 (by decide)
    have hvalue : [2,2,4,8].prod -
        ((∑ i : Fin [2,2,4,8].length, ([2,2,4,8].get i)^2) - ([2,2,4,8].length - 1)) =
          43 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
