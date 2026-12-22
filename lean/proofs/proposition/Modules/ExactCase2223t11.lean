import Dot11TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t11_inverse :
    let w := QuotientWitness.f2223_t11
    let X := w.state 13
    let F := w.action [2,2,2,3] 13
    let cols := w.columnPair (b := 13) (by decide) f2223_t11_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse11 minor11 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries11 _ inverse_entryTable11
  intro i
  fin_cases i
  · exact entryRow11_0
  · exact entryRow11_1
  · exact entryRow11_2
  · exact entryRow11_3
  · exact entryRow11_4
  · exact entryRow11_5
  · exact entryRow11_6
  · exact entryRow11_7
  · exact entryRow11_8
  · exact entryRow11_9
  · exact entryRow11_10
  · exact entryRow11_11
  · exact entryRow11_12
  · exact entryRow11_13
  · exact entryRow11_14
  · exact entryRow11_15
  · exact entryRow11_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t11_eq_126 : principalMinimum [2,2,2,3,11] = 126 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t11 13
      (by decide) (by decide) FiniteChecks.f2223_t11_rows_lt FiniteChecks.f2223_t11_cols_lt
      FiniteChecks.f2223_t11_inverse
  · have lower := principalMinimum_lower [2,2,2,3,11] 4 (by decide)
    have hvalue : [2,2,2,3,11].prod -
        ((∑ i : Fin [2,2,2,3,11].length, ([2,2,2,3,11].get i)^2) - ([2,2,2,3,11].length - 1)) =
          126 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
