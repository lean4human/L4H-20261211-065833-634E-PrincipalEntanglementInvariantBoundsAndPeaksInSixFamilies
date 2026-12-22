import Dot20TableInverse
import ConcreteLabels2223
import PrincipalRankBound

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t20_inverse :
    let w := QuotientWitness.f2223_t20
    let X := w.state 4
    let F := w.action [2,2,2,3] 4
    let cols := w.columnPair (b := 4) (by decide) f2223_t20_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse20 minor20 = true
  apply QuotientModel.checkInverse_of_entry_table _ _ entries20 _ inverse_entryTable20
  intro i
  fin_cases i
  · exact entryRow20_0
  · exact entryRow20_1
  · exact entryRow20_2
  · exact entryRow20_3
  · exact entryRow20_4
  · exact entryRow20_5
  · exact entryRow20_6
  · exact entryRow20_7
  · exact entryRow20_8
  · exact entryRow20_9
  · exact entryRow20_10
  · exact entryRow20_11
  · exact entryRow20_12
  · exact entryRow20_13
  · exact entryRow20_14
  · exact entryRow20_15
  · exact entryRow20_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t20_eq_63 : principalMinimum [2,2,2,3,20] = 63 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t20 4
      (by decide) (by decide) FiniteChecks.f2223_t20_rows_lt FiniteChecks.f2223_t20_cols_lt
      FiniteChecks.f2223_t20_inverse
  · have lower := principalMinimum_lower [2,2,2,3,20] 4 (by decide)
    have hvalue : [2,2,2,3,20].prod -
        ((∑ i : Fin [2,2,2,3,20].length, ([2,2,2,3,20].get i)^2) - ([2,2,2,3,20].length - 1)) =
          63 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
