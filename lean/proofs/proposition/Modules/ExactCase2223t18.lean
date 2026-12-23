import Dot18TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t18_inverse :
    let w := QuotientWitness.f2223_t18
    let X := w.state 6
    let F := w.action [2,2,2,3] 6
    let cols := w.columnPair (b := 6) (by decide) f2223_t18_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse18 minor18 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries18 _ inverse_entryTable18
  intro i
  fin_cases i
  · exact entryRow18_0
  · exact entryRow18_1
  · exact entryRow18_2
  · exact entryRow18_3
  · exact entryRow18_4
  · exact entryRow18_5
  · exact entryRow18_6
  · exact entryRow18_7
  · exact entryRow18_8
  · exact entryRow18_9
  · exact entryRow18_10
  · exact entryRow18_11
  · exact entryRow18_12
  · exact entryRow18_13
  · exact entryRow18_14
  · exact entryRow18_15
  · exact entryRow18_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t18_eq_91 : principalMinimum [2,2,2,3,18] = 91 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t18 6
      (by decide) (by decide) FiniteChecks.f2223_t18_rows_lt FiniteChecks.f2223_t18_cols_lt
      FiniteChecks.f2223_t18_inverse
  · have lower := principalMinimum_lower [2,2,2,3,18] 4 (by decide)
    have hvalue : [2,2,2,3,18].prod -
        ((∑ i : Fin [2,2,2,3,18].length, ([2,2,2,3,18].get i)^2) - ([2,2,2,3,18].length - 1)) =
          91 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
