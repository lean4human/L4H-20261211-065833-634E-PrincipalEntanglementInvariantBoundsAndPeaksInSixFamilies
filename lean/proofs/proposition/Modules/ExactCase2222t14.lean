import ConcreteLabels2222
import FiniteWitnessChecks2222_t14_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t14_eq_sixteen : principalMinimum [2,2,2,2,14] = 16 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t14 2
      (by decide) (by decide) FiniteChecks.f2222_t14_rows_lt FiniteChecks.f2222_t14_cols_lt
      FiniteChecks.f2222_t14_inverse
  · have lower := principalMinimum_lower [2,2,2,2,14] 4 (by decide)
    have hvalue : [2,2,2,2,14].prod -
        ((∑ i : Fin [2,2,2,2,14].length, ([2,2,2,2,14].get i)^2) - ([2,2,2,2,14].length - 1)) =
          16 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
