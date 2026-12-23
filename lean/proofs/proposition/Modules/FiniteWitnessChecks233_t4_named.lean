import Witness233t4FirstRows
import Witness233t4LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t4_inverse :
    let w := QuotientWitness.f233_t4
    let X := w.state 14
    let F := w.action [2,3,3] 14
    let cols := w.columnPair (b := 14) (by decide) f233_t4_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t4.inverse Witness233t4.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t4_0
  · exact row233t4_1
  · exact row233t4_2
  · exact row233t4_3
  · exact row233t4_4
  · exact row233t4_5
  · exact row233t4_6
  · exact row233t4_7
  · exact row233t4_8
  · exact row233t4_9
  · exact row233t4_10
  · exact row233t4_11
  · exact row233t4_12
  · exact row233t4_13
  · exact row233t4_14
  · exact row233t4_15
  · exact row233t4_16
  · exact row233t4_17
  · exact row233t4_18

end PrincipalNullity.FiniteChecks
