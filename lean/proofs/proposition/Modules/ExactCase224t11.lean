import ConcreteLabels224
import FiniteWitnessChecks224_t11_named
import PrincipalRankBound

namespace PrincipalNullity

theorem principalMinimum_224t11_eq_thirtyfour : principalMinimum [2,2,4,11] = 34 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,4] labels224 QuotientWitness.f224_t11 5
      (by decide) (by decide) FiniteChecks.f224_t11_rows_lt FiniteChecks.f224_t11_cols_lt
      FiniteChecks.f224_t11_inverse
  · have lower := principalMinimum_lower [2,2,4,11] 3 (by decide)
    have hvalue : [2,2,4,11].prod -
        ((∑ i : Fin [2,2,4,11].length, ([2,2,4,11].get i)^2) - ([2,2,4,11].length - 1)) =
          34 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
