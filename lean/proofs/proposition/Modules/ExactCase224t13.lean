import ConcreteLabels224
import FiniteWitnessChecks224_t13_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t13_eq_eighteen : principalMinimum [2,2,4,13] = 18 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t13 3
      (by decide) (by decide) FiniteChecks.f224_t13_rows_lt FiniteChecks.f224_t13_cols_lt
      FiniteChecks.f224_t13_inverse
  · have lower := principalMinimum_lower [2,2,4,13] 3 (by decide)
    have hvalue : [2,2,4,13].prod -
        ((∑ i : Fin [2,2,4,13].length, ([2,2,4,13].get i)^2) - ([2,2,4,13].length - 1)) =
          18 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
