import Witness2222t9FirstRows
import Witness2222t9LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t9_inverse :
    let w := QuotientWitness.f2222_t9
    let X := w.state 7
    let F := w.action [2,2,2,2] 7
    let cols := w.columnPair (b := 7) (by decide) f2222_t9_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t9.inverse Witness2222t9.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t9_0
  · exact row2222t9_1
  · exact row2222t9_2
  · exact row2222t9_3
  · exact row2222t9_4
  · exact row2222t9_5
  · exact row2222t9_6
  · exact row2222t9_7
  · exact row2222t9_8
  · exact row2222t9_9
  · exact row2222t9_10
  · exact row2222t9_11

end PrincipalNullity.FiniteChecks
