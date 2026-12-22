import ConcreteLabels2222
import FiniteWitnessChecks2222_t6_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t6_eq_fortyeight : principalMinimum [2,2,2,2,6] = 48 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t6 10
      (by decide) (by decide) FiniteChecks.f2222_t6_rows_lt FiniteChecks.f2222_t6_cols_lt
      FiniteChecks.f2222_t6_inverse
  · have lower := principalMinimum_lower [2,2,2,2,6] 4 (by decide)
    have hvalue : [2,2,2,2,6].prod -
        ((∑ i : Fin [2,2,2,2,6].length, ([2,2,2,2,6].get i)^2) - ([2,2,2,2,6].length - 1)) =
          48 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
