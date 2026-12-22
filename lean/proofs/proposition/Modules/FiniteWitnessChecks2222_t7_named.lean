import Witness2222t7FirstRows
import Witness2222t7LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t7_inverse :
    let w := QuotientWitness.f2222_t7
    let X := w.state 9
    let F := w.action [2,2,2,2] 9
    let cols := w.columnPair (b := 9) (by decide) f2222_t7_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t7.inverse Witness2222t7.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t7_0
  · exact row2222t7_1
  · exact row2222t7_2
  · exact row2222t7_3
  · exact row2222t7_4
  · exact row2222t7_5
  · exact row2222t7_6
  · exact row2222t7_7
  · exact row2222t7_8
  · exact row2222t7_9
  · exact row2222t7_10
  · exact row2222t7_11

end PrincipalNullity.FiniteChecks
