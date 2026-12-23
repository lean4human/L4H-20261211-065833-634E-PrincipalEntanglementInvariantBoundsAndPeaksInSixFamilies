import ConcreteLabels2223
import Witness2223t6FirstRows
import Witness2223t6LastRows
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t6_inverse :
    let w := QuotientWitness.f2223_t6
    let X := w.state 18
    let F := w.action [2,2,2,3] 18
    let cols := w.columnPair (b := 18) (by decide) f2223_t6_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse6 minor6 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t6_0
  · exact row2223t6_1
  · exact row2223t6_2
  · exact row2223t6_3
  · exact row2223t6_4
  · exact row2223t6_5
  · exact row2223t6_6
  · exact row2223t6_7
  · exact row2223t6_8
  · exact row2223t6_9
  · exact row2223t6_10
  · exact row2223t6_11
  · exact row2223t6_12
  · exact row2223t6_13
  · exact row2223t6_14
  · exact row2223t6_15
  · exact row2223t6_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t6_eq_91 : principalMinimum [2,2,2,3,6] = 91 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t6 18
      (by decide) (by decide) FiniteChecks.f2223_t6_rows_lt FiniteChecks.f2223_t6_cols_lt
      FiniteChecks.f2223_t6_inverse
  · have lower := principalMinimum_lower [2,2,2,3,6] 4 (by decide)
    have hvalue : [2,2,2,3,6].prod -
        ((∑ i : Fin [2,2,2,3,6].length, ([2,2,2,3,6].get i)^2) - ([2,2,2,3,6].length - 1)) =
          91 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
