import ConcreteLabels224
import FiniteWitnessChecks224_t14_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t14_eq_seven : principalMinimum [2,2,4,14] = 7 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t14 2
      (by decide) (by decide) FiniteChecks.f224_t14_rows_lt FiniteChecks.f224_t14_cols_lt
      FiniteChecks.f224_t14_inverse
  · have lower := principalMinimum_lower [2,2,4,14] 3 (by decide)
    have hvalue : [2,2,4,14].prod -
        ((∑ i : Fin [2,2,4,14].length, ([2,2,4,14].get i)^2) - ([2,2,4,14].length - 1)) =
          7 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
