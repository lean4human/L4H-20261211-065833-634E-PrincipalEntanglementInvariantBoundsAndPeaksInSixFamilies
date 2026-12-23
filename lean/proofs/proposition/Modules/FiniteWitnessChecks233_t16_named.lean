import Witness233t16FirstRows
import Witness233t16LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t16_inverse :
    let w := QuotientWitness.f233_t16
    let X := w.state 2
    let F := w.action [2,3,3] 2
    let cols := w.columnPair (b := 2) (by decide) f233_t16_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t16.inverse Witness233t16.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t16_0
  · exact row233t16_1
  · exact row233t16_2
  · exact row233t16_3
  · exact row233t16_4
  · exact row233t16_5
  · exact row233t16_6
  · exact row233t16_7
  · exact row233t16_8
  · exact row233t16_9
  · exact row233t16_10
  · exact row233t16_11
  · exact row233t16_12
  · exact row233t16_13
  · exact row233t16_14
  · exact row233t16_15
  · exact row233t16_16
  · exact row233t16_17
  · exact row233t16_18

end PrincipalNullity.FiniteChecks
