import Witness2222t3FirstRows
import Witness2222t3LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t3_inverse :
    let w := QuotientWitness.f2222_t3
    let X := w.state 13
    let F := w.action [2,2,2,2] 13
    let cols := w.columnPair (b := 13) (by decide) f2222_t3_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t3.inverse Witness2222t3.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t3_0
  · exact row2222t3_1
  · exact row2222t3_2
  · exact row2222t3_3
  · exact row2222t3_4
  · exact row2222t3_5
  · exact row2222t3_6
  · exact row2222t3_7
  · exact row2222t3_8
  · exact row2222t3_9
  · exact row2222t3_10
  · exact row2222t3_11

end PrincipalNullity.FiniteChecks
