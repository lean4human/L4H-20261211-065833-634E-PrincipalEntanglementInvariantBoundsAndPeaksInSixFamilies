import Witness233t7FirstRows
import Witness233t7LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t7_inverse :
    let w := QuotientWitness.f233_t7
    let X := w.state 11
    let F := w.action [2,3,3] 11
    let cols := w.columnPair (b := 11) (by decide) f233_t7_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t7.inverse Witness233t7.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t7_0
  · exact row233t7_1
  · exact row233t7_2
  · exact row233t7_3
  · exact row233t7_4
  · exact row233t7_5
  · exact row233t7_6
  · exact row233t7_7
  · exact row233t7_8
  · exact row233t7_9
  · exact row233t7_10
  · exact row233t7_11
  · exact row233t7_12
  · exact row233t7_13
  · exact row233t7_14
  · exact row233t7_15
  · exact row233t7_16
  · exact row233t7_17
  · exact row233t7_18

end PrincipalNullity.FiniteChecks
