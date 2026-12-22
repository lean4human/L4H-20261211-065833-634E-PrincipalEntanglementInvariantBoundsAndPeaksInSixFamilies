import Witness2222t2FirstRows
import Witness2222t2LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t2_inverse :
    let w := QuotientWitness.f2222_t2
    let X := w.state 14
    let F := w.action [2,2,2,2] 14
    let cols := w.columnPair (b := 14) (by decide) f2222_t2_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t2.inverse Witness2222t2.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t2_0
  · exact row2222t2_1
  · exact row2222t2_2
  · exact row2222t2_3
  · exact row2222t2_4
  · exact row2222t2_5
  · exact row2222t2_6
  · exact row2222t2_7
  · exact row2222t2_8
  · exact row2222t2_9
  · exact row2222t2_10
  · exact row2222t2_11

end PrincipalNullity.FiniteChecks
