import ConcreteLabels224
import FiniteWitnessChecks224_t5_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t5_eq_thirtyfour : principalMinimum [2,2,4,5] = 34 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t5 11
      (by decide) (by decide) FiniteChecks.f224_t5_rows_lt FiniteChecks.f224_t5_cols_lt
      FiniteChecks.f224_t5_inverse
  · have lower := principalMinimum_lower [2,2,4,5] 3 (by decide)
    have hvalue : [2,2,4,5].prod -
        ((∑ i : Fin [2,2,4,5].length, ([2,2,4,5].get i)^2) - ([2,2,4,5].length - 1)) =
          34 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
