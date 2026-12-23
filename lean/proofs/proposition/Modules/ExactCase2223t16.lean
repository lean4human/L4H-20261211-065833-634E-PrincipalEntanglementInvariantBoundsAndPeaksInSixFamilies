import Dot16TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t16_inverse :
    let w := QuotientWitness.f2223_t16
    let X := w.state 8
    let F := w.action [2,2,2,3] 8
    let cols := w.columnPair (b := 8) (by decide) f2223_t16_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse16 minor16 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries16 _ inverse_entryTable16
  intro i
  fin_cases i
  · exact entryRow16_0
  · exact entryRow16_1
  · exact entryRow16_2
  · exact entryRow16_3
  · exact entryRow16_4
  · exact entryRow16_5
  · exact entryRow16_6
  · exact entryRow16_7
  · exact entryRow16_8
  · exact entryRow16_9
  · exact entryRow16_10
  · exact entryRow16_11
  · exact entryRow16_12
  · exact entryRow16_13
  · exact entryRow16_14
  · exact entryRow16_15
  · exact entryRow16_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t16_eq_111 : principalMinimum [2,2,2,3,16] = 111 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t16 8
      (by decide) (by decide) FiniteChecks.f2223_t16_rows_lt FiniteChecks.f2223_t16_cols_lt
      FiniteChecks.f2223_t16_inverse
  · have lower := principalMinimum_lower [2,2,2,3,16] 4 (by decide)
    have hvalue : [2,2,2,3,16].prod -
        ((∑ i : Fin [2,2,2,3,16].length, ([2,2,2,3,16].get i)^2) - ([2,2,2,3,16].length - 1)) =
          111 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
