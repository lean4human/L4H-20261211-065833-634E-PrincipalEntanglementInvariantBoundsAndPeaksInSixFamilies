import ConcreteLabels233
import FiniteWitnessChecks233_t13_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t13_eq_fortysix : principalMinimum [2,3,3,13] = 46 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t13 5
      (by decide) (by decide) FiniteChecks.f233_t13_rows_lt FiniteChecks.f233_t13_cols_lt
      FiniteChecks.f233_t13_inverse
  · have lower := principalMinimum_lower [2,3,3,13] 3 (by decide)
    have hvalue : [2,3,3,13].prod -
        ((∑ i : Fin [2,3,3,13].length, ([2,3,3,13].get i)^2) - ([2,3,3,13].length - 1)) =
          46 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
