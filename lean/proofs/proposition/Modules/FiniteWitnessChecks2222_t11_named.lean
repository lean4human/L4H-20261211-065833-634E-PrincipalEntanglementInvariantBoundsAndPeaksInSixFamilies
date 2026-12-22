import Witness2222t11FirstRows
import Witness2222t11LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t11_inverse :
    let w := QuotientWitness.f2222_t11
    let X := w.state 5
    let F := w.action [2,2,2,2] 5
    let cols := w.columnPair (b := 5) (by decide) f2222_t11_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t11.inverse Witness2222t11.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t11_0
  · exact row2222t11_1
  · exact row2222t11_2
  · exact row2222t11_3
  · exact row2222t11_4
  · exact row2222t11_5
  · exact row2222t11_6
  · exact row2222t11_7
  · exact row2222t11_8
  · exact row2222t11_9
  · exact row2222t11_10
  · exact row2222t11_11

end PrincipalNullity.FiniteChecks
