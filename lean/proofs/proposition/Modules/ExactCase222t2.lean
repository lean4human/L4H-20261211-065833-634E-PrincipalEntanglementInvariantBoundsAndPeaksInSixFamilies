import ConcreteLabels222
import FiniteWitnessChecks222_t2_to_2
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_222t2_eq_three : principalMinimum [2,2,2,2] = 3 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2] labels222 QuotientWitness.f222_t2 6
      (by decide) (by decide) FiniteChecks.f222_t2_rows_lt FiniteChecks.f222_t2_cols_lt
      FiniteChecks.f222_t2_inverse
  · have lower := principalMinimum_lower [2,2,2,2] 3 (by decide)
    have hvalue : [2,2,2,2].prod -
        ((∑ i : Fin [2,2,2,2].length, ([2,2,2,2].get i)^2) - ([2,2,2,2].length - 1)) = 3 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
