import Dot10TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t10_inverse :
    let w := QuotientWitness.f2223_t10
    let X := w.state 14
    let F := w.action [2,2,2,3] 14
    let cols := w.columnPair (b := 14) (by decide) f2223_t10_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse10 minor10 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries10 _ inverse_entryTable10
  intro i
  fin_cases i
  · exact entryRow10_0
  · exact entryRow10_1
  · exact entryRow10_2
  · exact entryRow10_3
  · exact entryRow10_4
  · exact entryRow10_5
  · exact entryRow10_6
  · exact entryRow10_7
  · exact entryRow10_8
  · exact entryRow10_9
  · exact entryRow10_10
  · exact entryRow10_11
  · exact entryRow10_12
  · exact entryRow10_13
  · exact entryRow10_14
  · exact entryRow10_15
  · exact entryRow10_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t10_eq_123 : principalMinimum [2,2,2,3,10] = 123 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t10 14
      (by decide) (by decide) FiniteChecks.f2223_t10_rows_lt FiniteChecks.f2223_t10_cols_lt
      FiniteChecks.f2223_t10_inverse
  · have lower := principalMinimum_lower [2,2,2,3,10] 4 (by decide)
    have hvalue : [2,2,2,3,10].prod -
        ((∑ i : Fin [2,2,2,3,10].length, ([2,2,2,3,10].get i)^2) - ([2,2,2,3,10].length - 1)) =
          123 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
