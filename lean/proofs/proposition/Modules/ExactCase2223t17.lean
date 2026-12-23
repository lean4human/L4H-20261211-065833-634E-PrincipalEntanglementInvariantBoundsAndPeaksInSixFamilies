import Dot17TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t17_inverse :
    let w := QuotientWitness.f2223_t17
    let X := w.state 7
    let F := w.action [2,2,2,3] 7
    let cols := w.columnPair (b := 7) (by decide) f2223_t17_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse17 minor17 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries17 _ inverse_entryTable17
  intro i
  fin_cases i
  · exact entryRow17_0
  · exact entryRow17_1
  · exact entryRow17_2
  · exact entryRow17_3
  · exact entryRow17_4
  · exact entryRow17_5
  · exact entryRow17_6
  · exact entryRow17_7
  · exact entryRow17_8
  · exact entryRow17_9
  · exact entryRow17_10
  · exact entryRow17_11
  · exact entryRow17_12
  · exact entryRow17_13
  · exact entryRow17_14
  · exact entryRow17_15
  · exact entryRow17_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t17_eq_102 : principalMinimum [2,2,2,3,17] = 102 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t17 7
      (by decide) (by decide) FiniteChecks.f2223_t17_rows_lt FiniteChecks.f2223_t17_cols_lt
      FiniteChecks.f2223_t17_inverse
  · have lower := principalMinimum_lower [2,2,2,3,17] 4 (by decide)
    have hvalue : [2,2,2,3,17].prod -
        ((∑ i : Fin [2,2,2,3,17].length, ([2,2,2,3,17].get i)^2) - ([2,2,2,3,17].length - 1)) =
          102 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
