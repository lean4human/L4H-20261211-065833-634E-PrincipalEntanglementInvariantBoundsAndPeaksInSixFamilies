import Witness233t1FirstRows
import Witness233t1LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t1_inverse :
    let w := QuotientWitness.f233_t1
    let X := w.state 17
    let F := w.action [2,3,3] 17
    let cols := w.columnPair (b := 17) (by decide) f233_t1_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t1.inverse Witness233t1.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t1_0
  · exact row233t1_1
  · exact row233t1_2
  · exact row233t1_3
  · exact row233t1_4
  · exact row233t1_5
  · exact row233t1_6
  · exact row233t1_7
  · exact row233t1_8
  · exact row233t1_9
  · exact row233t1_10
  · exact row233t1_11
  · exact row233t1_12
  · exact row233t1_13
  · exact row233t1_14
  · exact row233t1_15
  · exact row233t1_16

end PrincipalNullity.FiniteChecks
