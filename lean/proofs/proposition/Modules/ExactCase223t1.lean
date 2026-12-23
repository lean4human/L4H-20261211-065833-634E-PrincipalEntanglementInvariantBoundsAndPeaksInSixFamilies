import ConcreteLabels223
import FiniteWitnessChecks223_t1

namespace PrincipalNullity

theorem principalMinimum_223t1_eq_zero : principalMinimum [2,2,3,1] = 0 := by
  exact Nat.eq_zero_of_le_zero (principalMinimum_le_of_labelled_witness [2,2,3]
    labels223 QuotientWitness.f223_t1 11 (by decide) (by decide) FiniteChecks.f223_t1_rows_lt
    FiniteChecks.f223_t1_cols_lt FiniteChecks.f223_t1_inverse)

end PrincipalNullity
