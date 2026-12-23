import Witness2222t13FirstRows
import Witness2222t13LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t13_inverse :
    let w := QuotientWitness.f2222_t13
    let X := w.state 3
    let F := w.action [2,2,2,2] 3
    let cols := w.columnPair (b := 3) (by decide) f2222_t13_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t13.inverse Witness2222t13.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t13_0
  · exact row2222t13_1
  · exact row2222t13_2
  · exact row2222t13_3
  · exact row2222t13_4
  · exact row2222t13_5
  · exact row2222t13_6
  · exact row2222t13_7
  · exact row2222t13_8
  · exact row2222t13_9
  · exact row2222t13_10
  · exact row2222t13_11

end PrincipalNullity.FiniteChecks
