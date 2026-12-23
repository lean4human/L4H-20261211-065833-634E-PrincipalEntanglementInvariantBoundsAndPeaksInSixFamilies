import Witness233t14FirstRows
import Witness233t14LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t14_inverse :
    let w := QuotientWitness.f233_t14
    let X := w.state 4
    let F := w.action [2,3,3] 4
    let cols := w.columnPair (b := 4) (by decide) f233_t14_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t14.inverse Witness233t14.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t14_0
  · exact row233t14_1
  · exact row233t14_2
  · exact row233t14_3
  · exact row233t14_4
  · exact row233t14_5
  · exact row233t14_6
  · exact row233t14_7
  · exact row233t14_8
  · exact row233t14_9
  · exact row233t14_10
  · exact row233t14_11
  · exact row233t14_12
  · exact row233t14_13
  · exact row233t14_14
  · exact row233t14_15
  · exact row233t14_16
  · exact row233t14_17
  · exact row233t14_18

end PrincipalNullity.FiniteChecks
