import ConcreteLabels224
import FiniteWitnessChecks224_t10_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t10_eq_thirtynine : principalMinimum [2,2,4,10] = 39 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t10 6
      (by decide) (by decide) FiniteChecks.f224_t10_rows_lt FiniteChecks.f224_t10_cols_lt
      FiniteChecks.f224_t10_inverse
  · have lower := principalMinimum_lower [2,2,4,10] 3 (by decide)
    have hvalue : [2,2,4,10].prod -
        ((∑ i : Fin [2,2,4,10].length, ([2,2,4,10].get i)^2) - ([2,2,4,10].length - 1)) =
          39 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
