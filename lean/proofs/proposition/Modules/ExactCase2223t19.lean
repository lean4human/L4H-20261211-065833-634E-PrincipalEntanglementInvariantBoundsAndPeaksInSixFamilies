import Dot19TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t19_inverse :
    let w := QuotientWitness.f2223_t19
    let X := w.state 5
    let F := w.action [2,2,2,3] 5
    let cols := w.columnPair (b := 5) (by decide) f2223_t19_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse19 minor19 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries19 _ inverse_entryTable19
  intro i
  fin_cases i
  · exact entryRow19_0
  · exact entryRow19_1
  · exact entryRow19_2
  · exact entryRow19_3
  · exact entryRow19_4
  · exact entryRow19_5
  · exact entryRow19_6
  · exact entryRow19_7
  · exact entryRow19_8
  · exact entryRow19_9
  · exact entryRow19_10
  · exact entryRow19_11
  · exact entryRow19_12
  · exact entryRow19_13
  · exact entryRow19_14
  · exact entryRow19_15
  · exact entryRow19_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t19_eq_78 : principalMinimum [2,2,2,3,19] = 78 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t19 5
      (by decide) (by decide) FiniteChecks.f2223_t19_rows_lt FiniteChecks.f2223_t19_cols_lt
      FiniteChecks.f2223_t19_inverse
  · have lower := principalMinimum_lower [2,2,2,3,19] 4 (by decide)
    have hvalue : [2,2,2,3,19].prod -
        ((∑ i : Fin [2,2,2,3,19].length, ([2,2,2,3,19].get i)^2) - ([2,2,2,3,19].length - 1)) =
          78 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
