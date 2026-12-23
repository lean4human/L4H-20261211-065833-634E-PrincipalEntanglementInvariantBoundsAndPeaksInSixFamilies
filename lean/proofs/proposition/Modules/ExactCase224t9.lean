import ConcreteLabels224
import FiniteWitnessChecks224_t9_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t9_eq_fortytwo : principalMinimum [2,2,4,9] = 42 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t9 7
      (by decide) (by decide) FiniteChecks.f224_t9_rows_lt FiniteChecks.f224_t9_cols_lt
      FiniteChecks.f224_t9_inverse
  · have lower := principalMinimum_lower [2,2,4,9] 3 (by decide)
    have hvalue : [2,2,4,9].prod -
        ((∑ i : Fin [2,2,4,9].length, ([2,2,4,9].get i)^2) - ([2,2,4,9].length - 1)) =
          42 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
