import Witness2222t5FirstRows
import Witness2222t5LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t5_inverse :
    let w := QuotientWitness.f2222_t5
    let X := w.state 11
    let F := w.action [2,2,2,2] 11
    let cols := w.columnPair (b := 11) (by decide) f2222_t5_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t5.inverse Witness2222t5.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t5_0
  · exact row2222t5_1
  · exact row2222t5_2
  · exact row2222t5_3
  · exact row2222t5_4
  · exact row2222t5_5
  · exact row2222t5_6
  · exact row2222t5_7
  · exact row2222t5_8
  · exact row2222t5_9
  · exact row2222t5_10
  · exact row2222t5_11

end PrincipalNullity.FiniteChecks
