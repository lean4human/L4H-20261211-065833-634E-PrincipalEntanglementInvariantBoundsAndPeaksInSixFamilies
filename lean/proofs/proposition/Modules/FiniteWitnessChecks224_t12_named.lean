import Witness224t12FirstRows
import Witness224t12LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t12_inverse :
    let w := QuotientWitness.f224_t12
    let X := w.state 4
    let F := w.action [2,2,4] 4
    let cols := w.columnPair (b := 4) (by decide) f224_t12_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness224t12.inverse Witness224t12.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row224t12_0
  · exact row224t12_1
  · exact row224t12_2
  · exact row224t12_3
  · exact row224t12_4
  · exact row224t12_5
  · exact row224t12_6
  · exact row224t12_7
  · exact row224t12_8
  · exact row224t12_9
  · exact row224t12_10
  · exact row224t12_11
  · exact row224t12_12
  · exact row224t12_13
  · exact row224t12_14
  · exact row224t12_15
  · exact row224t12_16
  · exact row224t12_17
  · exact row224t12_18
  · exact row224t12_19
  · exact row224t12_20

end PrincipalNullity.FiniteChecks
