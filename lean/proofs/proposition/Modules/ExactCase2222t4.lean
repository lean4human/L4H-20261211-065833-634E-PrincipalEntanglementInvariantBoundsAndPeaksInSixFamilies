import ConcreteLabels2222
import FiniteWitnessChecks2222_t4_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t4_eq_thirtysix : principalMinimum [2,2,2,2,4] = 36 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t4 12
      (by decide) (by decide) FiniteChecks.f2222_t4_rows_lt FiniteChecks.f2222_t4_cols_lt
      FiniteChecks.f2222_t4_inverse
  · have lower := principalMinimum_lower [2,2,2,2,4] 4 (by decide)
    have hvalue : [2,2,2,2,4].prod -
        ((∑ i : Fin [2,2,2,2,4].length, ([2,2,2,2,4].get i)^2) - ([2,2,2,2,4].length - 1)) =
          36 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
