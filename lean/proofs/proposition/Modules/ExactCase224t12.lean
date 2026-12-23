import ConcreteLabels224
import FiniteWitnessChecks224_t12_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t12_eq_twentyseven : principalMinimum [2,2,4,12] = 27 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t12 4
      (by decide) (by decide) FiniteChecks.f224_t12_rows_lt FiniteChecks.f224_t12_cols_lt
      FiniteChecks.f224_t12_inverse
  · have lower := principalMinimum_lower [2,2,4,12] 3 (by decide)
    have hvalue : [2,2,4,12].prod -
        ((∑ i : Fin [2,2,4,12].length, ([2,2,4,12].get i)^2) - ([2,2,4,12].length - 1)) =
          27 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
