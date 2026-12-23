import QuotientInverseRows
import ConcreteLabels2223
import PrincipalRankBound
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t3_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t3.order,
      QuotientWitness.f2223_t3.row i < 21 := by
  decide +kernel

theorem f2223_t3_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t3.order,
      QuotientWitness.f2223_t3.col j < 21 * QuotientWitness.f2223_t3.t := by
  decide +kernel


abbrev minor3 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t3
  let X := w.state 21
  let F := w.action [2,2,2,3] 21
  let cols := w.columnPair (b := 21) (by decide) f2223_t3_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse3 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t3.inverse

theorem row2223t3_0 : QuotientModel.checkInverseRow inverse3 minor3 0 = true := by
  decide +kernel

theorem row2223t3_1 : QuotientModel.checkInverseRow inverse3 minor3 1 = true := by
  decide +kernel

theorem row2223t3_2 : QuotientModel.checkInverseRow inverse3 minor3 2 = true := by
  decide +kernel

theorem row2223t3_3 : QuotientModel.checkInverseRow inverse3 minor3 3 = true := by
  decide +kernel

theorem row2223t3_4 : QuotientModel.checkInverseRow inverse3 minor3 4 = true := by
  decide +kernel

theorem row2223t3_5 : QuotientModel.checkInverseRow inverse3 minor3 5 = true := by
  decide +kernel

theorem row2223t3_6 : QuotientModel.checkInverseRow inverse3 minor3 6 = true := by
  decide +kernel

theorem row2223t3_7 : QuotientModel.checkInverseRow inverse3 minor3 7 = true := by
  decide +kernel

theorem row2223t3_8 : QuotientModel.checkInverseRow inverse3 minor3 8 = true := by
  decide +kernel

theorem row2223t3_9 : QuotientModel.checkInverseRow inverse3 minor3 9 = true := by
  decide +kernel

theorem row2223t3_10 : QuotientModel.checkInverseRow inverse3 minor3 10 = true := by
  decide +kernel

theorem row2223t3_11 : QuotientModel.checkInverseRow inverse3 minor3 11 = true := by
  decide +kernel

theorem row2223t3_12 : QuotientModel.checkInverseRow inverse3 minor3 12 = true := by
  decide +kernel

theorem row2223t3_13 : QuotientModel.checkInverseRow inverse3 minor3 13 = true := by
  decide +kernel

theorem row2223t3_14 : QuotientModel.checkInverseRow inverse3 minor3 14 = true := by
  decide +kernel

theorem row2223t3_15 : QuotientModel.checkInverseRow inverse3 minor3 15 = true := by
  decide +kernel

theorem row2223t3_16 : QuotientModel.checkInverseRow inverse3 minor3 16 = true := by
  decide +kernel

theorem f2223_t3_inverse :
    let w := QuotientWitness.f2223_t3
    let X := w.state 21
    let F := w.action [2,2,2,3] 21
    let cols := w.columnPair (b := 21) (by decide) f2223_t3_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse3 minor3 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t3_0
  · exact row2223t3_1
  · exact row2223t3_2
  · exact row2223t3_3
  · exact row2223t3_4
  · exact row2223t3_5
  · exact row2223t3_6
  · exact row2223t3_7
  · exact row2223t3_8
  · exact row2223t3_9
  · exact row2223t3_10
  · exact row2223t3_11
  · exact row2223t3_12
  · exact row2223t3_13
  · exact row2223t3_14
  · exact row2223t3_15
  · exact row2223t3_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t3_eq_46 : principalMinimum [2,2,2,3,3] = 46 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t3 21
      (by decide) (by decide) FiniteChecks.f2223_t3_rows_lt FiniteChecks.f2223_t3_cols_lt
      FiniteChecks.f2223_t3_inverse
  · have lower := principalMinimum_lower [2,2,2,3,3] 4 (by decide)
    have hvalue : [2,2,2,3,3].prod -
        ((∑ i : Fin [2,2,2,3,3].length, ([2,2,2,3,3].get i)^2) - ([2,2,2,3,3].length - 1)) =
          46 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
