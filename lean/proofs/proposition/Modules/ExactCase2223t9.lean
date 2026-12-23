import ConcreteLabels2223
import Witness2223t9FirstRows
import Witness2223t9LastRows
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t9_inverse :
    let w := QuotientWitness.f2223_t9
    let X := w.state 15
    let F := w.action [2,2,2,3] 15
    let cols := w.columnPair (b := 15) (by decide) f2223_t9_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse9 minor9 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t9_0
  · exact row2223t9_1
  · exact row2223t9_2
  · exact row2223t9_3
  · exact row2223t9_4
  · exact row2223t9_5
  · exact row2223t9_6
  · exact row2223t9_7
  · exact row2223t9_8
  · exact row2223t9_9
  · exact row2223t9_10
  · exact row2223t9_11
  · exact row2223t9_12
  · exact row2223t9_13
  · exact row2223t9_14
  · exact row2223t9_15
  · exact row2223t9_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t9_eq_118 : principalMinimum [2,2,2,3,9] = 118 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t9 15
      (by decide) (by decide) FiniteChecks.f2223_t9_rows_lt FiniteChecks.f2223_t9_cols_lt
      FiniteChecks.f2223_t9_inverse
  · have lower := principalMinimum_lower [2,2,2,3,9] 4 (by decide)
    have hvalue : [2,2,2,3,9].prod -
        ((∑ i : Fin [2,2,2,3,9].length, ([2,2,2,3,9].get i)^2) - ([2,2,2,3,9].length - 1)) =
          118 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
