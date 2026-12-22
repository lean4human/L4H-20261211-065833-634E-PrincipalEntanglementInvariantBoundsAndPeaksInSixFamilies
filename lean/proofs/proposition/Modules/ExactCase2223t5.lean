import QuotientInverseRows
import ConcreteLabels2223
import PrincipalRankBound
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t5_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t5.order,
      QuotientWitness.f2223_t5.row i < 21 := by
  decide +kernel

theorem f2223_t5_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t5.order,
      QuotientWitness.f2223_t5.col j < 19 * QuotientWitness.f2223_t5.t := by
  decide +kernel


abbrev minor5 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t5
  let X := w.state 19
  let F := w.action [2,2,2,3] 19
  let cols := w.columnPair (b := 19) (by decide) f2223_t5_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse5 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t5.inverse

theorem row2223t5_0 : QuotientModel.checkInverseRow inverse5 minor5 0 = true := by
  decide +kernel

theorem row2223t5_1 : QuotientModel.checkInverseRow inverse5 minor5 1 = true := by
  decide +kernel

theorem row2223t5_2 : QuotientModel.checkInverseRow inverse5 minor5 2 = true := by
  decide +kernel

theorem row2223t5_3 : QuotientModel.checkInverseRow inverse5 minor5 3 = true := by
  decide +kernel

theorem row2223t5_4 : QuotientModel.checkInverseRow inverse5 minor5 4 = true := by
  decide +kernel

theorem row2223t5_5 : QuotientModel.checkInverseRow inverse5 minor5 5 = true := by
  decide +kernel

theorem row2223t5_6 : QuotientModel.checkInverseRow inverse5 minor5 6 = true := by
  decide +kernel

theorem row2223t5_7 : QuotientModel.checkInverseRow inverse5 minor5 7 = true := by
  decide +kernel

theorem row2223t5_8 : QuotientModel.checkInverseRow inverse5 minor5 8 = true := by
  decide +kernel

theorem row2223t5_9 : QuotientModel.checkInverseRow inverse5 minor5 9 = true := by
  decide +kernel

theorem row2223t5_10 : QuotientModel.checkInverseRow inverse5 minor5 10 = true := by
  decide +kernel

theorem row2223t5_11 : QuotientModel.checkInverseRow inverse5 minor5 11 = true := by
  decide +kernel

theorem row2223t5_12 : QuotientModel.checkInverseRow inverse5 minor5 12 = true := by
  decide +kernel

theorem row2223t5_13 : QuotientModel.checkInverseRow inverse5 minor5 13 = true := by
  decide +kernel

theorem row2223t5_14 : QuotientModel.checkInverseRow inverse5 minor5 14 = true := by
  decide +kernel

theorem row2223t5_15 : QuotientModel.checkInverseRow inverse5 minor5 15 = true := by
  decide +kernel

theorem row2223t5_16 : QuotientModel.checkInverseRow inverse5 minor5 16 = true := by
  decide +kernel

theorem f2223_t5_inverse :
    let w := QuotientWitness.f2223_t5
    let X := w.state 19
    let F := w.action [2,2,2,3] 19
    let cols := w.columnPair (b := 19) (by decide) f2223_t5_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse5 minor5 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t5_0
  · exact row2223t5_1
  · exact row2223t5_2
  · exact row2223t5_3
  · exact row2223t5_4
  · exact row2223t5_5
  · exact row2223t5_6
  · exact row2223t5_7
  · exact row2223t5_8
  · exact row2223t5_9
  · exact row2223t5_10
  · exact row2223t5_11
  · exact row2223t5_12
  · exact row2223t5_13
  · exact row2223t5_14
  · exact row2223t5_15
  · exact row2223t5_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t5_eq_78 : principalMinimum [2,2,2,3,5] = 78 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t5 19
      (by decide) (by decide) FiniteChecks.f2223_t5_rows_lt FiniteChecks.f2223_t5_cols_lt
      FiniteChecks.f2223_t5_inverse
  · have lower := principalMinimum_lower [2,2,2,3,5] 4 (by decide)
    have hvalue : [2,2,2,3,5].prod -
        ((∑ i : Fin [2,2,2,3,5].length, ([2,2,2,3,5].get i)^2) - ([2,2,2,3,5].length - 1)) =
          78 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
