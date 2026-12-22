import Witness2222t12FirstRows
import Witness2222t12LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t12_inverse :
    let w := QuotientWitness.f2222_t12
    let X := w.state 4
    let F := w.action [2,2,2,2] 4
    let cols := w.columnPair (b := 4) (by decide) f2222_t12_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness2222t12.inverse Witness2222t12.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2222t12_0
  · exact row2222t12_1
  · exact row2222t12_2
  · exact row2222t12_3
  · exact row2222t12_4
  · exact row2222t12_5
  · exact row2222t12_6
  · exact row2222t12_7
  · exact row2222t12_8
  · exact row2222t12_9
  · exact row2222t12_10
  · exact row2222t12_11

end PrincipalNullity.FiniteChecks
