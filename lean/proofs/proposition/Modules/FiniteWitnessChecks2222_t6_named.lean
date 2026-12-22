import Witness2222t6FirstRows
import Witness2222t6LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t6_inverse :
    let w := QuotientWitness.f2222_t6
    let X := w.state 10
    let F := w.action [2,2,2,2] 10
    let cols := w.columnPair (b := 10) (by decide) f2222_t6_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t6.inverse Witness2222t6.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t6_0
  · exact row2222t6_1
  · exact row2222t6_2
  · exact row2222t6_3
  · exact row2222t6_4
  · exact row2222t6_5
  · exact row2222t6_6
  · exact row2222t6_7
  · exact row2222t6_8
  · exact row2222t6_9
  · exact row2222t6_10
  · exact row2222t6_11

end PrincipalNullity.FiniteChecks
