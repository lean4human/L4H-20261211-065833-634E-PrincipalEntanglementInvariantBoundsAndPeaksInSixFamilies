import Witness233t17FirstRows
import Witness233t17LastRows

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t17_inverse :
    let w := QuotientWitness.f233_t17
    let X := w.state 1
    let F := w.action [2,3,3] 1
    let cols := w.columnPair (b := 1) (by decide) f233_t17_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse Witness233t17.inverse Witness233t17.minor = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row233t17_0
  · exact row233t17_1
  · exact row233t17_2
  · exact row233t17_3
  · exact row233t17_4
  · exact row233t17_5
  · exact row233t17_6
  · exact row233t17_7
  · exact row233t17_8
  · exact row233t17_9
  · exact row233t17_10
  · exact row233t17_11
  · exact row233t17_12
  · exact row233t17_13
  · exact row233t17_14
  · exact row233t17_15
  · exact row233t17_16

end PrincipalNullity.FiniteChecks
