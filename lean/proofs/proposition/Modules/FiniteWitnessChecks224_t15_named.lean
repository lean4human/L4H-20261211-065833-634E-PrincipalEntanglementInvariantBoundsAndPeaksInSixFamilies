import Witness224t15FirstRows
import Witness224t15LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t15_inverse :
    let w := QuotientWitness.f224_t15
    let X := w.state 1
    let F := w.action [2,2,4] 1
    let cols := w.columnPair (b := 1) (by decide) f224_t15_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness224t15.inverse Witness224t15.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row224t15_0
  · exact row224t15_1
  · exact row224t15_2
  · exact row224t15_3
  · exact row224t15_4
  · exact row224t15_5
  · exact row224t15_6
  · exact row224t15_7
  · exact row224t15_8
  · exact row224t15_9
  · exact row224t15_10
  · exact row224t15_11
  · exact row224t15_12
  · exact row224t15_13
  · exact row224t15_14

end PrincipalNullity.FiniteChecks
