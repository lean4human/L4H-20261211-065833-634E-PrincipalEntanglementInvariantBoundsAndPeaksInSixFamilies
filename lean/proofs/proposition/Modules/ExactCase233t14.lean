import ConcreteLabels233
import FiniteWitnessChecks233_t14_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t14_eq_thirtyseven : principalMinimum [2,3,3,14] = 37 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t14 4
      (by decide) (by decide) FiniteChecks.f233_t14_rows_lt FiniteChecks.f233_t14_cols_lt
      FiniteChecks.f233_t14_inverse
  · have lower := principalMinimum_lower [2,3,3,14] 3 (by decide)
    have hvalue : [2,3,3,14].prod -
        ((∑ i : Fin [2,3,3,14].length, ([2,3,3,14].get i)^2) - ([2,3,3,14].length - 1)) =
          37 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
