import Witness224t14FirstRows
import Witness224t14LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t14_inverse :
    let w := QuotientWitness.f224_t14
    let X := w.state 2
    let F := w.action [2,2,4] 2
    let cols := w.columnPair (b := 2) (by decide) f224_t14_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness224t14.inverse Witness224t14.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row224t14_0
  · exact row224t14_1
  · exact row224t14_2
  · exact row224t14_3
  · exact row224t14_4
  · exact row224t14_5
  · exact row224t14_6
  · exact row224t14_7
  · exact row224t14_8
  · exact row224t14_9
  · exact row224t14_10
  · exact row224t14_11
  · exact row224t14_12
  · exact row224t14_13
  · exact row224t14_14
  · exact row224t14_15
  · exact row224t14_16
  · exact row224t14_17
  · exact row224t14_18
  · exact row224t14_19
  · exact row224t14_20

end PrincipalNullity.FiniteChecks
