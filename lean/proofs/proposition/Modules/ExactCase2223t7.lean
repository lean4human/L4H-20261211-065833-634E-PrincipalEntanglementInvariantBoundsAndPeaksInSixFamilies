import ConcreteLabels2223
import Witness2223t7FirstRows
import Witness2223t7LastRows
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t7_inverse :
    let w := QuotientWitness.f2223_t7
    let X := w.state 17
    let F := w.action [2,2,2,3] 17
    let cols := w.columnPair (b := 17) (by decide) f2223_t7_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse7 minor7 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t7_0
  · exact row2223t7_1
  · exact row2223t7_2
  · exact row2223t7_3
  · exact row2223t7_4
  · exact row2223t7_5
  · exact row2223t7_6
  · exact row2223t7_7
  · exact row2223t7_8
  · exact row2223t7_9
  · exact row2223t7_10
  · exact row2223t7_11
  · exact row2223t7_12
  · exact row2223t7_13
  · exact row2223t7_14
  · exact row2223t7_15
  · exact row2223t7_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t7_eq_102 : principalMinimum [2,2,2,3,7] = 102 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t7 17
      (by decide) (by decide) FiniteChecks.f2223_t7_rows_lt FiniteChecks.f2223_t7_cols_lt
      FiniteChecks.f2223_t7_inverse
  · have lower := principalMinimum_lower [2,2,2,3,7] 4 (by decide)
    have hvalue : [2,2,2,3,7].prod -
        ((∑ i : Fin [2,2,2,3,7].length, ([2,2,2,3,7].get i)^2) - ([2,2,2,3,7].length - 1)) =
          102 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
