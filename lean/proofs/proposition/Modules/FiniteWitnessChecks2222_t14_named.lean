import Witness2222t14FirstRows
import Witness2222t14LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t14_inverse :
    let w := QuotientWitness.f2222_t14
    let X := w.state 2
    let F := w.action [2,2,2,2] 2
    let cols := w.columnPair (b := 2) (by decide) f2222_t14_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t14.inverse Witness2222t14.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t14_0
  · exact row2222t14_1
  · exact row2222t14_2
  · exact row2222t14_3
  · exact row2222t14_4
  · exact row2222t14_5
  · exact row2222t14_6
  · exact row2222t14_7
  · exact row2222t14_8
  · exact row2222t14_9
  · exact row2222t14_10
  · exact row2222t14_11

end PrincipalNullity.FiniteChecks
