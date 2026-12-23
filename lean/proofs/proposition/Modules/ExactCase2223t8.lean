import ConcreteLabels2223
import Witness2223t8FirstRows
import Witness2223t8LastRows
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t8_inverse :
    let w := QuotientWitness.f2223_t8
    let X := w.state 16
    let F := w.action [2,2,2,3] 16
    let cols := w.columnPair (b := 16) (by decide) f2223_t8_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse8 minor8 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t8_0
  · exact row2223t8_1
  · exact row2223t8_2
  · exact row2223t8_3
  · exact row2223t8_4
  · exact row2223t8_5
  · exact row2223t8_6
  · exact row2223t8_7
  · exact row2223t8_8
  · exact row2223t8_9
  · exact row2223t8_10
  · exact row2223t8_11
  · exact row2223t8_12
  · exact row2223t8_13
  · exact row2223t8_14
  · exact row2223t8_15
  · exact row2223t8_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t8_eq_111 : principalMinimum [2,2,2,3,8] = 111 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t8 16
      (by decide) (by decide) FiniteChecks.f2223_t8_rows_lt FiniteChecks.f2223_t8_cols_lt
      FiniteChecks.f2223_t8_inverse
  · have lower := principalMinimum_lower [2,2,2,3,8] 4 (by decide)
    have hvalue : [2,2,2,3,8].prod -
        ((∑ i : Fin [2,2,2,3,8].length, ([2,2,2,3,8].get i)^2) - ([2,2,2,3,8].length - 1)) =
          111 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
