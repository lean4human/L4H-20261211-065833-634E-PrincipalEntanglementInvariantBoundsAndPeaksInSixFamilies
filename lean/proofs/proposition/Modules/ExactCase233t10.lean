import ConcreteLabels233
import FiniteWitnessChecks233_t10_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t10_eq_sixtyone : principalMinimum [2,3,3,10] = 61 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t10 8
      (by decide) (by decide) FiniteChecks.f233_t10_rows_lt FiniteChecks.f233_t10_cols_lt
      FiniteChecks.f233_t10_inverse
  · have lower := principalMinimum_lower [2,3,3,10] 3 (by decide)
    have hvalue : [2,3,3,10].prod -
        ((∑ i : Fin [2,3,3,10].length, ([2,3,3,10].get i)^2) - ([2,3,3,10].length - 1)) =
          61 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
