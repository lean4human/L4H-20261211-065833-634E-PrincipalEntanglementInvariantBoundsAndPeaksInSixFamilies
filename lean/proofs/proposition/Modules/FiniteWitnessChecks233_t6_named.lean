import Witness233t6FirstRows
import Witness233t6LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t6_inverse :
    let w := QuotientWitness.f233_t6
    let X := w.state 12
    let F := w.action [2,3,3] 12
    let cols := w.columnPair (b := 12) (by decide) f233_t6_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t6.inverse Witness233t6.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t6_0
  · exact row233t6_1
  · exact row233t6_2
  · exact row233t6_3
  · exact row233t6_4
  · exact row233t6_5
  · exact row233t6_6
  · exact row233t6_7
  · exact row233t6_8
  · exact row233t6_9
  · exact row233t6_10
  · exact row233t6_11
  · exact row233t6_12
  · exact row233t6_13
  · exact row233t6_14
  · exact row233t6_15
  · exact row233t6_16
  · exact row233t6_17
  · exact row233t6_18

end PrincipalNullity.FiniteChecks
