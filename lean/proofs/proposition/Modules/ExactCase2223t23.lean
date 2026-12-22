import Dot23TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t23_inverse :
    let w := QuotientWitness.f2223_t23
    let X := w.state 1
    let F := w.action [2,2,2,3] 1
    let cols := w.columnPair (b := 1) (by decide) f2223_t23_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse23 minor23 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries23 _ inverse_entryTable23
  intro i
  fin_cases i
  · exact entryRow23_0
  · exact entryRow23_1
  · exact entryRow23_2
  · exact entryRow23_3
  · exact entryRow23_4
  · exact entryRow23_5
  · exact entryRow23_6
  · exact entryRow23_7
  · exact entryRow23_8
  · exact entryRow23_9
  · exact entryRow23_10
  · exact entryRow23_11
  · exact entryRow23_12
  · exact entryRow23_13
  · exact entryRow23_14
  · exact entryRow23_15
  · exact entryRow23_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t23_eq_6 : principalMinimum [2,2,2,3,23] = 6 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t23 1
      (by decide) (by decide) FiniteChecks.f2223_t23_rows_lt FiniteChecks.f2223_t23_cols_lt
      FiniteChecks.f2223_t23_inverse
  · have lower := principalMinimum_lower [2,2,2,3,23] 4 (by decide)
    have hvalue : [2,2,2,3,23].prod -
        ((∑ i : Fin [2,2,2,3,23].length, ([2,2,2,3,23].get i)^2) - ([2,2,2,3,23].length - 1)) =
          6 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
