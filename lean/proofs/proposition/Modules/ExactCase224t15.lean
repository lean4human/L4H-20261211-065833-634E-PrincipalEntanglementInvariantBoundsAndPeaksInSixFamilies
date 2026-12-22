import ConcreteLabels224
import FiniteWitnessChecks224_t15_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t15_eq_zero : principalMinimum [2,2,4,15] = 0 := by
  exact Nat.eq_zero_of_le_zero (principalMinimum_le_of_labelled_witness [2,2,4] labels224
    QuotientWitness.f224_t15 1 (by decide) (by decide) FiniteChecks.f224_t15_rows_lt
    FiniteChecks.f224_t15_cols_lt FiniteChecks.f224_t15_inverse)

end PrincipalNullity
