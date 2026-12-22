import Witness233t9FirstRows
import Witness233t9LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t9_inverse :
    let w := QuotientWitness.f233_t9
    let X := w.state 9
    let F := w.action [2,3,3] 9
    let cols := w.columnPair (b := 9) (by decide) f233_t9_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t9.inverse Witness233t9.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t9_0
  · exact row233t9_1
  · exact row233t9_2
  · exact row233t9_3
  · exact row233t9_4
  · exact row233t9_5
  · exact row233t9_6
  · exact row233t9_7
  · exact row233t9_8
  · exact row233t9_9
  · exact row233t9_10
  · exact row233t9_11
  · exact row233t9_12
  · exact row233t9_13
  · exact row233t9_14
  · exact row233t9_15
  · exact row233t9_16
  · exact row233t9_17
  · exact row233t9_18

end PrincipalNullity.FiniteChecks
