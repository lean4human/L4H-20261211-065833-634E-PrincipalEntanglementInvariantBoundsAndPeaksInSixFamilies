import Dot14TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t14_inverse :
    let w := QuotientWitness.f2223_t14
    let X := w.state 10
    let F := w.action [2,2,2,3] 10
    let cols := w.columnPair (b := 10) (by decide) f2223_t14_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse14 minor14 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries14 _ inverse_entryTable14
  intro i
  fin_cases i
  · exact entryRow14_0
  · exact entryRow14_1
  · exact entryRow14_2
  · exact entryRow14_3
  · exact entryRow14_4
  · exact entryRow14_5
  · exact entryRow14_6
  · exact entryRow14_7
  · exact entryRow14_8
  · exact entryRow14_9
  · exact entryRow14_10
  · exact entryRow14_11
  · exact entryRow14_12
  · exact entryRow14_13
  · exact entryRow14_14
  · exact entryRow14_15
  · exact entryRow14_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t14_eq_123 : principalMinimum [2,2,2,3,14] = 123 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t14 10
      (by decide) (by decide) FiniteChecks.f2223_t14_rows_lt FiniteChecks.f2223_t14_cols_lt
      FiniteChecks.f2223_t14_inverse
  · have lower := principalMinimum_lower [2,2,2,3,14] 4 (by decide)
    have hvalue : [2,2,2,3,14].prod -
        ((∑ i : Fin [2,2,2,3,14].length, ([2,2,2,3,14].get i)^2) - ([2,2,2,3,14].length - 1)) =
          123 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
