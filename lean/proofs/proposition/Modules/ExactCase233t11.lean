import ConcreteLabels233
import FiniteWitnessChecks233_t11_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_233t11_eq_fiftyeight : principalMinimum [2,3,3,11] = 58 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,3,3] labels233 QuotientWitness.f233_t11 7
      (by decide) (by decide) FiniteChecks.f233_t11_rows_lt FiniteChecks.f233_t11_cols_lt
      FiniteChecks.f233_t11_inverse
  · have lower := principalMinimum_lower [2,3,3,11] 3 (by decide)
    have hvalue : [2,3,3,11].prod -
        ((∑ i : Fin [2,3,3,11].length, ([2,3,3,11].get i)^2) - ([2,3,3,11].length - 1)) =
          58 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
