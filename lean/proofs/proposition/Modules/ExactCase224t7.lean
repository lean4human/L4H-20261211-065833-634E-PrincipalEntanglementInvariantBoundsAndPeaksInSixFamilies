import ConcreteLabels224
import FiniteWitnessChecks224_t7_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t7_eq_fortytwo : principalMinimum [2,2,4,7] = 42 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t7 9
      (by decide) (by decide) FiniteChecks.f224_t7_rows_lt FiniteChecks.f224_t7_cols_lt
      FiniteChecks.f224_t7_inverse
  · have lower := principalMinimum_lower [2,2,4,7] 3 (by decide)
    have hvalue : [2,2,4,7].prod -
        ((∑ i : Fin [2,2,4,7].length, ([2,2,4,7].get i)^2) - ([2,2,4,7].length - 1)) =
          42 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
