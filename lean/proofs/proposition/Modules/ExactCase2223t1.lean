import QuotientInverseRows
import ConcreteLabels2223
import PrincipalRankBound
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t1_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t1.order,
      QuotientWitness.f2223_t1.row i < 21 := by
  decide +kernel

theorem f2223_t1_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t1.order,
      QuotientWitness.f2223_t1.col j < 23 * QuotientWitness.f2223_t1.t := by
  decide +kernel


abbrev minor1 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t1
  let X := w.state 23
  let F := w.action [2,2,2,3] 23
  let cols := w.columnPair (b := 23) (by decide) f2223_t1_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse1 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t1.inverse

theorem row2223t1_0 : QuotientModel.checkInverseRow inverse1 minor1 0 = true := by
  decide +kernel

theorem row2223t1_1 : QuotientModel.checkInverseRow inverse1 minor1 1 = true := by
  decide +kernel

theorem row2223t1_2 : QuotientModel.checkInverseRow inverse1 minor1 2 = true := by
  decide +kernel

theorem row2223t1_3 : QuotientModel.checkInverseRow inverse1 minor1 3 = true := by
  decide +kernel

theorem row2223t1_4 : QuotientModel.checkInverseRow inverse1 minor1 4 = true := by
  decide +kernel

theorem row2223t1_5 : QuotientModel.checkInverseRow inverse1 minor1 5 = true := by
  decide +kernel

theorem row2223t1_6 : QuotientModel.checkInverseRow inverse1 minor1 6 = true := by
  decide +kernel

theorem row2223t1_7 : QuotientModel.checkInverseRow inverse1 minor1 7 = true := by
  decide +kernel

theorem row2223t1_8 : QuotientModel.checkInverseRow inverse1 minor1 8 = true := by
  decide +kernel

theorem row2223t1_9 : QuotientModel.checkInverseRow inverse1 minor1 9 = true := by
  decide +kernel

theorem row2223t1_10 : QuotientModel.checkInverseRow inverse1 minor1 10 = true := by
  decide +kernel

theorem row2223t1_11 : QuotientModel.checkInverseRow inverse1 minor1 11 = true := by
  decide +kernel

theorem row2223t1_12 : QuotientModel.checkInverseRow inverse1 minor1 12 = true := by
  decide +kernel

theorem row2223t1_13 : QuotientModel.checkInverseRow inverse1 minor1 13 = true := by
  decide +kernel

theorem row2223t1_14 : QuotientModel.checkInverseRow inverse1 minor1 14 = true := by
  decide +kernel

theorem row2223t1_15 : QuotientModel.checkInverseRow inverse1 minor1 15 = true := by
  decide +kernel

theorem row2223t1_16 : QuotientModel.checkInverseRow inverse1 minor1 16 = true := by
  decide +kernel

theorem f2223_t1_inverse :
    let w := QuotientWitness.f2223_t1
    let X := w.state 23
    let F := w.action [2,2,2,3] 23
    let cols := w.columnPair (b := 23) (by decide) f2223_t1_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse1 minor1 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t1_0
  · exact row2223t1_1
  · exact row2223t1_2
  · exact row2223t1_3
  · exact row2223t1_4
  · exact row2223t1_5
  · exact row2223t1_6
  · exact row2223t1_7
  · exact row2223t1_8
  · exact row2223t1_9
  · exact row2223t1_10
  · exact row2223t1_11
  · exact row2223t1_12
  · exact row2223t1_13
  · exact row2223t1_14
  · exact row2223t1_15
  · exact row2223t1_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t1_eq_6 : principalMinimum [2,2,2,3,1] = 6 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t1 23
      (by decide) (by decide) FiniteChecks.f2223_t1_rows_lt FiniteChecks.f2223_t1_cols_lt
      FiniteChecks.f2223_t1_inverse
  · have lower := principalMinimum_lower [2,2,2,3,1] 4 (by decide)
    have hvalue : [2,2,2,3,1].prod -
        ((∑ i : Fin [2,2,2,3,1].length, ([2,2,2,3,1].get i)^2) - ([2,2,2,3,1].length - 1)) =
          6 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
