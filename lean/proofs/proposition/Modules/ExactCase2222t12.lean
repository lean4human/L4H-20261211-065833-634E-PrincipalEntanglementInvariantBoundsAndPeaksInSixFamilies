import ConcreteLabels2222
import FiniteWitnessChecks2222_t12_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t12_eq_thirtysix : principalMinimum [2,2,2,2,12] = 36 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t12 4
      (by decide) (by decide) FiniteChecks.f2222_t12_rows_lt FiniteChecks.f2222_t12_cols_lt
      FiniteChecks.f2222_t12_inverse
  · have lower := principalMinimum_lower [2,2,2,2,12] 4 (by decide)
    have hvalue : [2,2,2,2,12].prod -
        ((∑ i : Fin [2,2,2,2,12].length, ([2,2,2,2,12].get i)^2) - ([2,2,2,2,12].length - 1)) =
          36 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
