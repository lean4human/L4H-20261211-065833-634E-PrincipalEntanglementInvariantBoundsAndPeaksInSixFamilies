import Witness233t2FirstRows
import Witness233t2LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t2_inverse :
    let w := QuotientWitness.f233_t2
    let X := w.state 16
    let F := w.action [2,3,3] 16
    let cols := w.columnPair (b := 16) (by decide) f233_t2_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t2.inverse Witness233t2.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t2_0
  · exact row233t2_1
  · exact row233t2_2
  · exact row233t2_3
  · exact row233t2_4
  · exact row233t2_5
  · exact row233t2_6
  · exact row233t2_7
  · exact row233t2_8
  · exact row233t2_9
  · exact row233t2_10
  · exact row233t2_11
  · exact row233t2_12
  · exact row233t2_13
  · exact row233t2_14
  · exact row233t2_15
  · exact row233t2_16
  · exact row233t2_17
  · exact row233t2_18

end PrincipalNullity.FiniteChecks
