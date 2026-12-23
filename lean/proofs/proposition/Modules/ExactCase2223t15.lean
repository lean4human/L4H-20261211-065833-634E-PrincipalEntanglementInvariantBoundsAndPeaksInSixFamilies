import Dot15TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t15_inverse :
    let w := QuotientWitness.f2223_t15
    let X := w.state 9
    let F := w.action [2,2,2,3] 9
    let cols := w.columnPair (b := 9) (by decide) f2223_t15_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse15 minor15 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries15 _ inverse_entryTable15
  intro i
  fin_cases i
  · exact entryRow15_0
  · exact entryRow15_1
  · exact entryRow15_2
  · exact entryRow15_3
  · exact entryRow15_4
  · exact entryRow15_5
  · exact entryRow15_6
  · exact entryRow15_7
  · exact entryRow15_8
  · exact entryRow15_9
  · exact entryRow15_10
  · exact entryRow15_11
  · exact entryRow15_12
  · exact entryRow15_13
  · exact entryRow15_14
  · exact entryRow15_15
  · exact entryRow15_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t15_eq_118 : principalMinimum [2,2,2,3,15] = 118 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t15 9
      (by decide) (by decide) FiniteChecks.f2223_t15_rows_lt FiniteChecks.f2223_t15_cols_lt
      FiniteChecks.f2223_t15_inverse
  · have lower := principalMinimum_lower [2,2,2,3,15] 4 (by decide)
    have hvalue : [2,2,2,3,15].prod -
        ((∑ i : Fin [2,2,2,3,15].length, ([2,2,2,3,15].get i)^2) - ([2,2,2,3,15].length - 1)) =
          118 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
