import Dot22TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t22_inverse :
    let w := QuotientWitness.f2223_t22
    let X := w.state 2
    let F := w.action [2,2,2,3] 2
    let cols := w.columnPair (b := 2) (by decide) f2223_t22_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse22 minor22 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries22 _ inverse_entryTable22
  intro i
  fin_cases i
  · exact entryRow22_0
  · exact entryRow22_1
  · exact entryRow22_2
  · exact entryRow22_3
  · exact entryRow22_4
  · exact entryRow22_5
  · exact entryRow22_6
  · exact entryRow22_7
  · exact entryRow22_8
  · exact entryRow22_9
  · exact entryRow22_10
  · exact entryRow22_11
  · exact entryRow22_12
  · exact entryRow22_13
  · exact entryRow22_14
  · exact entryRow22_15
  · exact entryRow22_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t22_eq_27 : principalMinimum [2,2,2,3,22] = 27 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t22 2
      (by decide) (by decide) FiniteChecks.f2223_t22_rows_lt FiniteChecks.f2223_t22_cols_lt
      FiniteChecks.f2223_t22_inverse
  · have lower := principalMinimum_lower [2,2,2,3,22] 4 (by decide)
    have hvalue : [2,2,2,3,22].prod -
        ((∑ i : Fin [2,2,2,3,22].length, ([2,2,2,3,22].get i)^2) - ([2,2,2,3,22].length - 1)) =
          27 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
