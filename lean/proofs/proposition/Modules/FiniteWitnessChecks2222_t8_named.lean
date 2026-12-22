import Witness2222t8FirstRows
import Witness2222t8LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t8_inverse :
    let w := QuotientWitness.f2222_t8
    let X := w.state 8
    let F := w.action [2,2,2,2] 8
    let cols := w.columnPair (b := 8) (by decide) f2222_t8_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t8.inverse Witness2222t8.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t8_0
  · exact row2222t8_1
  · exact row2222t8_2
  · exact row2222t8_3
  · exact row2222t8_4
  · exact row2222t8_5
  · exact row2222t8_6
  · exact row2222t8_7
  · exact row2222t8_8
  · exact row2222t8_9
  · exact row2222t8_10
  · exact row2222t8_11

end PrincipalNullity.FiniteChecks
