import QuotientInverseRows
import ConcreteLabels2223
import PrincipalRankBound
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t2_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t2.order,
      QuotientWitness.f2223_t2.row i < 21 := by
  decide +kernel

theorem f2223_t2_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t2.order,
      QuotientWitness.f2223_t2.col j < 22 * QuotientWitness.f2223_t2.t := by
  decide +kernel


abbrev minor2 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t2
  let X := w.state 22
  let F := w.action [2,2,2,3] 22
  let cols := w.columnPair (b := 22) (by decide) f2223_t2_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse2 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t2.inverse

theorem row2223t2_0 : QuotientModel.checkInverseRow inverse2 minor2 0 = true := by
  decide +kernel

theorem row2223t2_1 : QuotientModel.checkInverseRow inverse2 minor2 1 = true := by
  decide +kernel

theorem row2223t2_2 : QuotientModel.checkInverseRow inverse2 minor2 2 = true := by
  decide +kernel

theorem row2223t2_3 : QuotientModel.checkInverseRow inverse2 minor2 3 = true := by
  decide +kernel

theorem row2223t2_4 : QuotientModel.checkInverseRow inverse2 minor2 4 = true := by
  decide +kernel

theorem row2223t2_5 : QuotientModel.checkInverseRow inverse2 minor2 5 = true := by
  decide +kernel

theorem row2223t2_6 : QuotientModel.checkInverseRow inverse2 minor2 6 = true := by
  decide +kernel

theorem row2223t2_7 : QuotientModel.checkInverseRow inverse2 minor2 7 = true := by
  decide +kernel

theorem row2223t2_8 : QuotientModel.checkInverseRow inverse2 minor2 8 = true := by
  decide +kernel

theorem row2223t2_9 : QuotientModel.checkInverseRow inverse2 minor2 9 = true := by
  decide +kernel

theorem row2223t2_10 : QuotientModel.checkInverseRow inverse2 minor2 10 = true := by
  decide +kernel

theorem row2223t2_11 : QuotientModel.checkInverseRow inverse2 minor2 11 = true := by
  decide +kernel

theorem row2223t2_12 : QuotientModel.checkInverseRow inverse2 minor2 12 = true := by
  decide +kernel

theorem row2223t2_13 : QuotientModel.checkInverseRow inverse2 minor2 13 = true := by
  decide +kernel

theorem row2223t2_14 : QuotientModel.checkInverseRow inverse2 minor2 14 = true := by
  decide +kernel

theorem row2223t2_15 : QuotientModel.checkInverseRow inverse2 minor2 15 = true := by
  decide +kernel

theorem row2223t2_16 : QuotientModel.checkInverseRow inverse2 minor2 16 = true := by
  decide +kernel

theorem f2223_t2_inverse :
    let w := QuotientWitness.f2223_t2
    let X := w.state 22
    let F := w.action [2,2,2,3] 22
    let cols := w.columnPair (b := 22) (by decide) f2223_t2_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse2 minor2 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t2_0
  · exact row2223t2_1
  · exact row2223t2_2
  · exact row2223t2_3
  · exact row2223t2_4
  · exact row2223t2_5
  · exact row2223t2_6
  · exact row2223t2_7
  · exact row2223t2_8
  · exact row2223t2_9
  · exact row2223t2_10
  · exact row2223t2_11
  · exact row2223t2_12
  · exact row2223t2_13
  · exact row2223t2_14
  · exact row2223t2_15
  · exact row2223t2_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t2_eq_27 : principalMinimum [2,2,2,3,2] = 27 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t2 22
      (by decide) (by decide) FiniteChecks.f2223_t2_rows_lt FiniteChecks.f2223_t2_cols_lt
      FiniteChecks.f2223_t2_inverse
  · have lower := principalMinimum_lower [2,2,2,3,2] 4 (by decide)
    have hvalue : [2,2,2,3,2].prod -
        ((∑ i : Fin [2,2,2,3,2].length, ([2,2,2,3,2].get i)^2) - ([2,2,2,3,2].length - 1)) =
          27 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
