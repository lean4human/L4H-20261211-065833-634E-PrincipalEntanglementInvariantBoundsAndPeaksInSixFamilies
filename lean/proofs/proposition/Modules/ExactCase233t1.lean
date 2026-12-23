import ConcreteLabels233
import FiniteWitnessChecks233_t1_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t1_eq_zero : principalMinimum [2,3,3,1] = 0 := by
  exact Nat.eq_zero_of_le_zero (principalMinimum_le_of_labelled_witness [2,3,3] labels233
    QuotientWitness.f233_t1 17 (by decide) (by decide) FiniteChecks.f233_t1_rows_lt
    FiniteChecks.f233_t1_cols_lt FiniteChecks.f233_t1_inverse)

end PrincipalNullity
