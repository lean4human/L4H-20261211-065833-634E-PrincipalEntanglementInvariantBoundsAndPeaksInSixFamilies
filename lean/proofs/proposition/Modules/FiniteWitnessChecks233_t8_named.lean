import Witness233t8FirstRows
import Witness233t8LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t8_inverse :
    let w := QuotientWitness.f233_t8
    let X := w.state 10
    let F := w.action [2,3,3] 10
    let cols := w.columnPair (b := 10) (by decide) f233_t8_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t8.inverse Witness233t8.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t8_0
  · exact row233t8_1
  · exact row233t8_2
  · exact row233t8_3
  · exact row233t8_4
  · exact row233t8_5
  · exact row233t8_6
  · exact row233t8_7
  · exact row233t8_8
  · exact row233t8_9
  · exact row233t8_10
  · exact row233t8_11
  · exact row233t8_12
  · exact row233t8_13
  · exact row233t8_14
  · exact row233t8_15
  · exact row233t8_16
  · exact row233t8_17
  · exact row233t8_18

end PrincipalNullity.FiniteChecks
