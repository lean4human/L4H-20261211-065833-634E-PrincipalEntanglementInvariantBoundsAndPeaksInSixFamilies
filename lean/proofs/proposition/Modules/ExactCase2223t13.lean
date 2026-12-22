import Dot13TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t13_inverse :
    let w := QuotientWitness.f2223_t13
    let X := w.state 11
    let F := w.action [2,2,2,3] 11
    let cols := w.columnPair (b := 11) (by decide) f2223_t13_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse13 minor13 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries13 _ inverse_entryTable13
  intro i
  fin_cases i
  · exact entryRow13_0
  · exact entryRow13_1
  · exact entryRow13_2
  · exact entryRow13_3
  · exact entryRow13_4
  · exact entryRow13_5
  · exact entryRow13_6
  · exact entryRow13_7
  · exact entryRow13_8
  · exact entryRow13_9
  · exact entryRow13_10
  · exact entryRow13_11
  · exact entryRow13_12
  · exact entryRow13_13
  · exact entryRow13_14
  · exact entryRow13_15
  · exact entryRow13_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t13_eq_126 : principalMinimum [2,2,2,3,13] = 126 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t13 11
      (by decide) (by decide) FiniteChecks.f2223_t13_rows_lt FiniteChecks.f2223_t13_cols_lt
      FiniteChecks.f2223_t13_inverse
  · have lower := principalMinimum_lower [2,2,2,3,13] 4 (by decide)
    have hvalue : [2,2,2,3,13].prod -
        ((∑ i : Fin [2,2,2,3,13].length, ([2,2,2,3,13].get i)^2) - ([2,2,2,3,13].length - 1)) =
          126 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
