import ConcreteLabels2222
import FiniteWitnessChecks2222_t10_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t10_eq_fortyeight : principalMinimum [2,2,2,2,10] = 48 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t10 6
      (by decide) (by decide) FiniteChecks.f2222_t10_rows_lt FiniteChecks.f2222_t10_cols_lt
      FiniteChecks.f2222_t10_inverse
  · have lower := principalMinimum_lower [2,2,2,2,10] 4 (by decide)
    have hvalue : [2,2,2,2,10].prod -
        ((∑ i : Fin [2,2,2,2,10].length, ([2,2,2,2,10].get i)^2) - ([2,2,2,2,10].length - 1)) =
          48 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
