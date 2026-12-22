import Witness233t13FirstRows
import Witness233t13LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t13_inverse :
    let w := QuotientWitness.f233_t13
    let X := w.state 5
    let F := w.action [2,3,3] 5
    let cols := w.columnPair (b := 5) (by decide) f233_t13_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t13.inverse Witness233t13.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t13_0
  · exact row233t13_1
  · exact row233t13_2
  · exact row233t13_3
  · exact row233t13_4
  · exact row233t13_5
  · exact row233t13_6
  · exact row233t13_7
  · exact row233t13_8
  · exact row233t13_9
  · exact row233t13_10
  · exact row233t13_11
  · exact row233t13_12
  · exact row233t13_13
  · exact row233t13_14
  · exact row233t13_15
  · exact row233t13_16
  · exact row233t13_17
  · exact row233t13_18

end PrincipalNullity.FiniteChecks
