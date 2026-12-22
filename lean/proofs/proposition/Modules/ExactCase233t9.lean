import ConcreteLabels233
import FiniteWitnessChecks233_t9_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t9_eq_sixtytwo : principalMinimum [2,3,3,9] = 62 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t9 9
      (by decide) (by decide) FiniteChecks.f233_t9_rows_lt FiniteChecks.f233_t9_cols_lt
      FiniteChecks.f233_t9_inverse
  · have lower := principalMinimum_lower [2,3,3,9] 3 (by decide)
    have hvalue : [2,3,3,9].prod -
        ((∑ i : Fin [2,3,3,9].length, ([2,3,3,9].get i)^2) - ([2,3,3,9].length - 1)) =
          62 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
