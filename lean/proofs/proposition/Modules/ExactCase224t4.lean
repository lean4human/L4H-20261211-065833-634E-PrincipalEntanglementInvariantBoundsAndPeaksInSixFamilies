import ConcreteLabels224
import FiniteWitnessChecks224_t4
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t4_eq_twentyseven : principalMinimum [2,2,4,4] = 27 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t4 12
      (by decide) (by decide) FiniteChecks.f224_t4_rows_lt FiniteChecks.f224_t4_cols_lt
      FiniteChecks.f224_t4_inverse
  · have lower := principalMinimum_lower [2,2,4,4] 3 (by decide)
    have hvalue : [2,2,4,4].prod -
        ((∑ i : Fin [2,2,4,4].length, ([2,2,4,4].get i)^2) - ([2,2,4,4].length - 1)) =
          27 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
