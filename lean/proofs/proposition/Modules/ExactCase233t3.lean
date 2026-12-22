import ConcreteLabels233
import FiniteWitnessChecks233_t3_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t3_eq_twentysix : principalMinimum [2,3,3,3] = 26 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t3 15
      (by decide) (by decide) FiniteChecks.f233_t3_rows_lt FiniteChecks.f233_t3_cols_lt
      FiniteChecks.f233_t3_inverse
  · have lower := principalMinimum_lower [2,3,3,3] 3 (by decide)
    have hvalue : [2,3,3,3].prod -
        ((∑ i : Fin [2,3,3,3].length, ([2,3,3,3].get i)^2) - ([2,3,3,3].length - 1)) =
          26 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
