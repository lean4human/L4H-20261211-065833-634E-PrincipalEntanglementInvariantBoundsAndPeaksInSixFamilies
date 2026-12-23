import ConcreteLabels233
import FiniteWitnessChecks233_t6_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t6_eq_fiftythree : principalMinimum [2,3,3,6] = 53 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t6 12
      (by decide) (by decide) FiniteChecks.f233_t6_rows_lt FiniteChecks.f233_t6_cols_lt
      FiniteChecks.f233_t6_inverse
  · have lower := principalMinimum_lower [2,3,3,6] 3 (by decide)
    have hvalue : [2,3,3,6].prod -
        ((∑ i : Fin [2,3,3,6].length, ([2,3,3,6].get i)^2) - ([2,3,3,6].length - 1)) =
          53 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
