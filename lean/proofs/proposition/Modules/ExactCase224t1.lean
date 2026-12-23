import ConcreteLabels224
import FiniteWitnessChecks224_t1
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t1_eq_zero : principalMinimum [2,2,4,1] = 0 := by
  exact Nat.eq_zero_of_le_zero (principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t1 15
      (by decide) (by decide) FiniteChecks.f224_t1_rows_lt FiniteChecks.f224_t1_cols_lt
      FiniteChecks.f224_t1_inverse)

end PrincipalNullity
