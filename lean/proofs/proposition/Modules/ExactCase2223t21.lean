import Dot21TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t21_inverse :
    let w := QuotientWitness.f2223_t21
    let X := w.state 3
    let F := w.action [2,2,2,3] 3
    let cols := w.columnPair (b := 3) (by decide) f2223_t21_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse21 minor21 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries21 _ inverse_entryTable21
  intro i
  fin_cases i
  · exact entryRow21_0
  · exact entryRow21_1
  · exact entryRow21_2
  · exact entryRow21_3
  · exact entryRow21_4
  · exact entryRow21_5
  · exact entryRow21_6
  · exact entryRow21_7
  · exact entryRow21_8
  · exact entryRow21_9
  · exact entryRow21_10
  · exact entryRow21_11
  · exact entryRow21_12
  · exact entryRow21_13
  · exact entryRow21_14
  · exact entryRow21_15
  · exact entryRow21_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t21_eq_46 : principalMinimum [2,2,2,3,21] = 46 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t21 3
      (by decide) (by decide) FiniteChecks.f2223_t21_rows_lt FiniteChecks.f2223_t21_cols_lt
      FiniteChecks.f2223_t21_inverse
  · have lower := principalMinimum_lower [2,2,2,3,21] 4 (by decide)
    have hvalue : [2,2,2,3,21].prod -
        ((∑ i : Fin [2,2,2,3,21].length, ([2,2,2,3,21].get i)^2) - ([2,2,2,3,21].length - 1)) =
          46 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
