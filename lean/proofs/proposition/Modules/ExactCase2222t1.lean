import ConcreteLabels2222
import FiniteWitnessChecks2222_t1_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t1_eq_three : principalMinimum [2,2,2,2,1] = 3 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t1 15
      (by decide) (by decide) FiniteChecks.f2222_t1_rows_lt FiniteChecks.f2222_t1_cols_lt
      FiniteChecks.f2222_t1_inverse
  · have lower := principalMinimum_lower [2,2,2,2,1] 4 (by decide)
    have hvalue : [2,2,2,2,1].prod -
        ((∑ i : Fin [2,2,2,2,1].length, ([2,2,2,2,1].get i)^2) - ([2,2,2,2,1].length - 1)) =
          3 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
