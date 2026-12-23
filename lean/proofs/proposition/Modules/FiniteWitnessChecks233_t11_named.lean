import Witness233t11FirstRows
import Witness233t11LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t11_inverse :
    let w := QuotientWitness.f233_t11
    let X := w.state 7
    let F := w.action [2,3,3] 7
    let cols := w.columnPair (b := 7) (by decide) f233_t11_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t11.inverse Witness233t11.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t11_0
  · exact row233t11_1
  · exact row233t11_2
  · exact row233t11_3
  · exact row233t11_4
  · exact row233t11_5
  · exact row233t11_6
  · exact row233t11_7
  · exact row233t11_8
  · exact row233t11_9
  · exact row233t11_10
  · exact row233t11_11
  · exact row233t11_12
  · exact row233t11_13
  · exact row233t11_14
  · exact row233t11_15
  · exact row233t11_16
  · exact row233t11_17
  · exact row233t11_18

end PrincipalNullity.FiniteChecks
