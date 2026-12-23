import Witness233t3FirstRows
import Witness233t3LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t3_inverse :
    let w := QuotientWitness.f233_t3
    let X := w.state 15
    let F := w.action [2,3,3] 15
    let cols := w.columnPair (b := 15) (by decide) f233_t3_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t3.inverse Witness233t3.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t3_0
  · exact row233t3_1
  · exact row233t3_2
  · exact row233t3_3
  · exact row233t3_4
  · exact row233t3_5
  · exact row233t3_6
  · exact row233t3_7
  · exact row233t3_8
  · exact row233t3_9
  · exact row233t3_10
  · exact row233t3_11
  · exact row233t3_12
  · exact row233t3_13
  · exact row233t3_14
  · exact row233t3_15
  · exact row233t3_16
  · exact row233t3_17
  · exact row233t3_18

end PrincipalNullity.FiniteChecks
