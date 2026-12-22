import Witness2222t1FirstRows
import Witness2222t1LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t1_inverse :
    let w := QuotientWitness.f2222_t1
    let X := w.state 15
    let F := w.action [2,2,2,2] 15
    let cols := w.columnPair (b := 15) (by decide) f2222_t1_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t1.inverse Witness2222t1.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t1_0
  · exact row2222t1_1
  · exact row2222t1_2
  · exact row2222t1_3
  · exact row2222t1_4
  · exact row2222t1_5
  · exact row2222t1_6
  · exact row2222t1_7
  · exact row2222t1_8
  · exact row2222t1_9
  · exact row2222t1_10
  · exact row2222t1_11

end PrincipalNullity.FiniteChecks
