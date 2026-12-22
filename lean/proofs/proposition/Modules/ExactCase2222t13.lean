import ConcreteLabels2222
import FiniteWitnessChecks2222_t13_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t13_eq_twentyseven : principalMinimum [2,2,2,2,13] = 27 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t13 3
      (by decide) (by decide) FiniteChecks.f2222_t13_rows_lt FiniteChecks.f2222_t13_cols_lt
      FiniteChecks.f2222_t13_inverse
  · have lower := principalMinimum_lower [2,2,2,2,13] 4 (by decide)
    have hvalue : [2,2,2,2,13].prod -
        ((∑ i : Fin [2,2,2,2,13].length, ([2,2,2,2,13].get i)^2) - ([2,2,2,2,13].length - 1)) =
          27 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
