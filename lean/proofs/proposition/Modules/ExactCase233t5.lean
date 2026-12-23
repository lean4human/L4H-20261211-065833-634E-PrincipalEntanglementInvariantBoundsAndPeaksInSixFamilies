import ConcreteLabels233
import FiniteWitnessChecks233_t5_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t5_eq_fortysix : principalMinimum [2,3,3,5] = 46 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t5 13
      (by decide) (by decide) FiniteChecks.f233_t5_rows_lt FiniteChecks.f233_t5_cols_lt
      FiniteChecks.f233_t5_inverse
  · have lower := principalMinimum_lower [2,3,3,5] 3 (by decide)
    have hvalue : [2,3,3,5].prod -
        ((∑ i : Fin [2,3,3,5].length, ([2,3,3,5].get i)^2) - ([2,3,3,5].length - 1)) =
          46 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
