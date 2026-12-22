import Witness233t12FirstRows
import Witness233t12LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t12_inverse :
    let w := QuotientWitness.f233_t12
    let X := w.state 6
    let F := w.action [2,3,3] 6
    let cols := w.columnPair (b := 6) (by decide) f233_t12_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t12.inverse Witness233t12.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t12_0
  · exact row233t12_1
  · exact row233t12_2
  · exact row233t12_3
  · exact row233t12_4
  · exact row233t12_5
  · exact row233t12_6
  · exact row233t12_7
  · exact row233t12_8
  · exact row233t12_9
  · exact row233t12_10
  · exact row233t12_11
  · exact row233t12_12
  · exact row233t12_13
  · exact row233t12_14
  · exact row233t12_15
  · exact row233t12_16
  · exact row233t12_17
  · exact row233t12_18

end PrincipalNullity.FiniteChecks
