import ConcreteLabels233
import FiniteWitnessChecks233_t16_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t16_eq_thirteen : principalMinimum [2,3,3,16] = 13 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t16 2
      (by decide) (by decide) FiniteChecks.f233_t16_rows_lt FiniteChecks.f233_t16_cols_lt
      FiniteChecks.f233_t16_inverse
  · have lower := principalMinimum_lower [2,3,3,16] 3 (by decide)
    have hvalue : [2,3,3,16].prod -
        ((∑ i : Fin [2,3,3,16].length, ([2,3,3,16].get i)^2) - ([2,3,3,16].length - 1)) =
          13 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
