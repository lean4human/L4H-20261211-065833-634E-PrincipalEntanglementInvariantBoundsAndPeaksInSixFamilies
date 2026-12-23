import Witness224t13FirstRows
import Witness224t13LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t13_inverse :
    let w := QuotientWitness.f224_t13
    let X := w.state 3
    let F := w.action [2,2,4] 3
    let cols := w.columnPair (b := 3) (by decide) f224_t13_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness224t13.inverse Witness224t13.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row224t13_0
  · exact row224t13_1
  · exact row224t13_2
  · exact row224t13_3
  · exact row224t13_4
  · exact row224t13_5
  · exact row224t13_6
  · exact row224t13_7
  · exact row224t13_8
  · exact row224t13_9
  · exact row224t13_10
  · exact row224t13_11
  · exact row224t13_12
  · exact row224t13_13
  · exact row224t13_14
  · exact row224t13_15
  · exact row224t13_16
  · exact row224t13_17
  · exact row224t13_18
  · exact row224t13_19
  · exact row224t13_20

end PrincipalNullity.FiniteChecks
