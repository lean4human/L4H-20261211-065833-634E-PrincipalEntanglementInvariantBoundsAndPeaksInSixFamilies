import ConcreteLabels233
import FiniteWitnessChecks233_t8_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t8_eq_sixtyone : principalMinimum [2,3,3,8] = 61 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t8 10
      (by decide) (by decide) FiniteChecks.f233_t8_rows_lt FiniteChecks.f233_t8_cols_lt
      FiniteChecks.f233_t8_inverse
  · have lower := principalMinimum_lower [2,3,3,8] 3 (by decide)
    have hvalue : [2,3,3,8].prod -
        ((∑ i : Fin [2,3,3,8].length, ([2,3,3,8].get i)^2) - ([2,3,3,8].length - 1)) =
          61 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
