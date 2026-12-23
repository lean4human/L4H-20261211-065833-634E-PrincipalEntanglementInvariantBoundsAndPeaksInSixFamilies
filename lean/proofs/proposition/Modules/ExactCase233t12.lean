import ConcreteLabels233
import FiniteWitnessChecks233_t12_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t12_eq_fiftythree : principalMinimum [2,3,3,12] = 53 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t12 6
      (by decide) (by decide) FiniteChecks.f233_t12_rows_lt FiniteChecks.f233_t12_cols_lt
      FiniteChecks.f233_t12_inverse
  · have lower := principalMinimum_lower [2,3,3,12] 3 (by decide)
    have hvalue : [2,3,3,12].prod -
        ((∑ i : Fin [2,3,3,12].length, ([2,3,3,12].get i)^2) - ([2,3,3,12].length - 1)) =
          53 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
