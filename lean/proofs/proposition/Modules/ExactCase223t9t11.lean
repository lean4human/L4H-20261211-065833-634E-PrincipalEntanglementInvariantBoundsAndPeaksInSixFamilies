import ConcreteLabels223
import FiniteWitnessChecks223_t9t11
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_223t9_eq_thirteen : principalMinimum [2,2,3,9] = 13 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t9 3
      (by decide) (by decide) FiniteChecks.f223_t9_rows_lt FiniteChecks.f223_t9_cols_lt
      FiniteChecks.f223_t9_inverse
  · have lower := principalMinimum_lower [2,2,3,9] 3 (by decide)
    have hvalue : [2,2,3,9].prod -
        ((∑ i : Fin [2,2,3,9].length, ([2,2,3,9].get i)^2) - ([2,2,3,9].length - 1)) =
          13 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_223t10_eq_six : principalMinimum [2,2,3,10] = 6 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t10 2
      (by decide) (by decide) FiniteChecks.f223_t10_rows_lt FiniteChecks.f223_t10_cols_lt
      FiniteChecks.f223_t10_inverse
  · have lower := principalMinimum_lower [2,2,3,10] 3 (by decide)
    have hvalue : [2,2,3,10].prod -
        ((∑ i : Fin [2,2,3,10].length, ([2,2,3,10].get i)^2) - ([2,2,3,10].length - 1)) =
          6 := by
      decide +kernel
    exact hvalue ▸ lower

theorem principalMinimum_223t11_eq_zero : principalMinimum [2,2,3,11] = 0 := by
  exact Nat.eq_zero_of_le_zero (principalMinimum_le_of_labelled_witness [2,2,3] labels223 QuotientWitness.f223_t11 1
      (by decide) (by decide) FiniteChecks.f223_t11_rows_lt FiniteChecks.f223_t11_cols_lt
      FiniteChecks.f223_t11_inverse)

end PrincipalNullity
