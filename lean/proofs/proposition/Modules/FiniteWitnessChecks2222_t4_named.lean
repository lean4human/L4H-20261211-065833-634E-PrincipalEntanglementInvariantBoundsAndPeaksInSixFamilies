import Witness2222t4FirstRows
import Witness2222t4LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t4_inverse :
    let w := QuotientWitness.f2222_t4
    let X := w.state 12
    let F := w.action [2,2,2,2] 12
    let cols := w.columnPair (b := 12) (by decide) f2222_t4_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t4.inverse Witness2222t4.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t4_0
  · exact row2222t4_1
  · exact row2222t4_2
  · exact row2222t4_3
  · exact row2222t4_4
  · exact row2222t4_5
  · exact row2222t4_6
  · exact row2222t4_7
  · exact row2222t4_8
  · exact row2222t4_9
  · exact row2222t4_10
  · exact row2222t4_11

end PrincipalNullity.FiniteChecks
