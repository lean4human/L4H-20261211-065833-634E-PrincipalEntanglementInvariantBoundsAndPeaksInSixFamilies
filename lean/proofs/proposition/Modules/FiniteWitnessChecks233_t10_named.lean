import Witness233t10FirstRows
import Witness233t10LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t10_inverse :
    let w := QuotientWitness.f233_t10
    let X := w.state 8
    let F := w.action [2,3,3] 8
    let cols := w.columnPair (b := 8) (by decide) f233_t10_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t10.inverse Witness233t10.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t10_0
  · exact row233t10_1
  · exact row233t10_2
  · exact row233t10_3
  · exact row233t10_4
  · exact row233t10_5
  · exact row233t10_6
  · exact row233t10_7
  · exact row233t10_8
  · exact row233t10_9
  · exact row233t10_10
  · exact row233t10_11
  · exact row233t10_12
  · exact row233t10_13
  · exact row233t10_14
  · exact row233t10_15
  · exact row233t10_16
  · exact row233t10_17
  · exact row233t10_18

end PrincipalNullity.FiniteChecks
