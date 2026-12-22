import ConcreteLabels233
import FiniteWitnessChecks233_t17_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t17_eq_zero : principalMinimum [2,3,3,17] = 0 := by
  exact Nat.eq_zero_of_le_zero (principalMinimum_le_of_labelled_witness [2,3,3] labels233
    QuotientWitness.f233_t17 1 (by decide) (by decide) FiniteChecks.f233_t17_rows_lt
    FiniteChecks.f233_t17_cols_lt FiniteChecks.f233_t17_inverse)

end PrincipalNullity
