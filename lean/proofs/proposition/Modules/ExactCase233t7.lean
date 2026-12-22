import ConcreteLabels233
import FiniteWitnessChecks233_t7_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t7_eq_fiftyeight : principalMinimum [2,3,3,7] = 58 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t7 11
      (by decide) (by decide) FiniteChecks.f233_t7_rows_lt FiniteChecks.f233_t7_cols_lt
      FiniteChecks.f233_t7_inverse
  · have lower := principalMinimum_lower [2,3,3,7] 3 (by decide)
    have hvalue : [2,3,3,7].prod -
        ((∑ i : Fin [2,3,3,7].length, ([2,3,3,7].get i)^2) - ([2,3,3,7].length - 1)) =
          58 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
