import Witness233t15FirstRows
import Witness233t15LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t15_inverse :
    let w := QuotientWitness.f233_t15
    let X := w.state 3
    let F := w.action [2,3,3] 3
    let cols := w.columnPair (b := 3) (by decide) f233_t15_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t15.inverse Witness233t15.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t15_0
  · exact row233t15_1
  · exact row233t15_2
  · exact row233t15_3
  · exact row233t15_4
  · exact row233t15_5
  · exact row233t15_6
  · exact row233t15_7
  · exact row233t15_8
  · exact row233t15_9
  · exact row233t15_10
  · exact row233t15_11
  · exact row233t15_12
  · exact row233t15_13
  · exact row233t15_14
  · exact row233t15_15
  · exact row233t15_16
  · exact row233t15_17
  · exact row233t15_18

end PrincipalNullity.FiniteChecks
