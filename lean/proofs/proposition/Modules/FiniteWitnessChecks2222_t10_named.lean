import Witness2222t10FirstRows
import Witness2222t10LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t10_inverse :
    let w := QuotientWitness.f2222_t10
    let X := w.state 6
    let F := w.action [2,2,2,2] 6
    let cols := w.columnPair (b := 6) (by decide) f2222_t10_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t10.inverse Witness2222t10.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t10_0
  · exact row2222t10_1
  · exact row2222t10_2
  · exact row2222t10_3
  · exact row2222t10_4
  · exact row2222t10_5
  · exact row2222t10_6
  · exact row2222t10_7
  · exact row2222t10_8
  · exact row2222t10_9
  · exact row2222t10_10
  · exact row2222t10_11

end PrincipalNullity.FiniteChecks
