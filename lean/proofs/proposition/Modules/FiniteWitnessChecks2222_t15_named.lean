import Witness2222t15FirstRows
import Witness2222t15LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t15_inverse :
    let w := QuotientWitness.f2222_t15
    let X := w.state 1
    let F := w.action [2,2,2,2] 1
    let cols := w.columnPair (b := 1) (by decide) f2222_t15_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t15.inverse Witness2222t15.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t15_0
  · exact row2222t15_1
  · exact row2222t15_2
  · exact row2222t15_3
  · exact row2222t15_4
  · exact row2222t15_5
  · exact row2222t15_6
  · exact row2222t15_7
  · exact row2222t15_8
  · exact row2222t15_9
  · exact row2222t15_10
  · exact row2222t15_11

end PrincipalNullity.FiniteChecks
