import Witness233t5FirstRows
import Witness233t5LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t5_inverse :
    let w := QuotientWitness.f233_t5
    let X := w.state 13
    let F := w.action [2,3,3] 13
    let cols := w.columnPair (b := 13) (by decide) f233_t5_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t5.inverse Witness233t5.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t5_0
  · exact row233t5_1
  · exact row233t5_2
  · exact row233t5_3
  · exact row233t5_4
  · exact row233t5_5
  · exact row233t5_6
  · exact row233t5_7
  · exact row233t5_8
  · exact row233t5_9
  · exact row233t5_10
  · exact row233t5_11
  · exact row233t5_12
  · exact row233t5_13
  · exact row233t5_14
  · exact row233t5_15
  · exact row233t5_16
  · exact row233t5_17
  · exact row233t5_18

end PrincipalNullity.FiniteChecks
