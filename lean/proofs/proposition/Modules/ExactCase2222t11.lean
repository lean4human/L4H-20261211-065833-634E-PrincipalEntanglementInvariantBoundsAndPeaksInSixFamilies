import ConcreteLabels2222
import FiniteWitnessChecks2222_t11_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_2222t11_eq_fortythree : principalMinimum [2,2,2,2,11] = 43 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,2] labels2222 QuotientWitness.f2222_t11 5
      (by decide) (by decide) FiniteChecks.f2222_t11_rows_lt FiniteChecks.f2222_t11_cols_lt
      FiniteChecks.f2222_t11_inverse
  · have lower := principalMinimum_lower [2,2,2,2,11] 4 (by decide)
    have hvalue : [2,2,2,2,11].prod -
        ((∑ i : Fin [2,2,2,2,11].length, ([2,2,2,2,11].get i)^2) - ([2,2,2,2,11].length - 1)) =
          43 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
