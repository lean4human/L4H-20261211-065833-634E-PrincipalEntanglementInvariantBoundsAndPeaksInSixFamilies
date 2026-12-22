import Dot12TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t12_inverse :
    let w := QuotientWitness.f2223_t12
    let X := w.state 12
    let F := w.action [2,2,2,3] 12
    let cols := w.columnPair (b := 12) (by decide) f2223_t12_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse12 minor12 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries12 _ inverse_entryTable12
  intro i
  fin_cases i
  · exact entryRow12_0
  · exact entryRow12_1
  · exact entryRow12_2
  · exact entryRow12_3
  · exact entryRow12_4
  · exact entryRow12_5
  · exact entryRow12_6
  · exact entryRow12_7
  · exact entryRow12_8
  · exact entryRow12_9
  · exact entryRow12_10
  · exact entryRow12_11
  · exact entryRow12_12
  · exact entryRow12_13
  · exact entryRow12_14
  · exact entryRow12_15
  · exact entryRow12_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t12_eq_127 : principalMinimum [2,2,2,3,12] = 127 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t12 12
      (by decide) (by decide) FiniteChecks.f2223_t12_rows_lt FiniteChecks.f2223_t12_cols_lt
      FiniteChecks.f2223_t12_inverse
  · have lower := principalMinimum_lower [2,2,2,3,12] 4 (by decide)
    have hvalue : [2,2,2,3,12].prod -
        ((∑ i : Fin [2,2,2,3,12].length, ([2,2,2,3,12].get i)^2) - ([2,2,2,3,12].length - 1)) =
          127 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
