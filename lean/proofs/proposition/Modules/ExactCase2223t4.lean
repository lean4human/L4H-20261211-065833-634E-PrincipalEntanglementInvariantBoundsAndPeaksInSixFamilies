import QuotientInverseRows
import ConcreteLabels2223
import PrincipalRankBound
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t4_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t4.order,
      QuotientWitness.f2223_t4.row i < 21 := by
  decide +kernel

theorem f2223_t4_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t4.order,
      QuotientWitness.f2223_t4.col j < 20 * QuotientWitness.f2223_t4.t := by
  decide +kernel


abbrev minor4 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t4
  let X := w.state 20
  let F := w.action [2,2,2,3] 20
  let cols := w.columnPair (b := 20) (by decide) f2223_t4_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse4 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t4.inverse

theorem row2223t4_0 : QuotientModel.checkInverseRow inverse4 minor4 0 = true := by
  decide +kernel

theorem row2223t4_1 : QuotientModel.checkInverseRow inverse4 minor4 1 = true := by
  decide +kernel

theorem row2223t4_2 : QuotientModel.checkInverseRow inverse4 minor4 2 = true := by
  decide +kernel

theorem row2223t4_3 : QuotientModel.checkInverseRow inverse4 minor4 3 = true := by
  decide +kernel

theorem row2223t4_4 : QuotientModel.checkInverseRow inverse4 minor4 4 = true := by
  decide +kernel

theorem row2223t4_5 : QuotientModel.checkInverseRow inverse4 minor4 5 = true := by
  decide +kernel

theorem row2223t4_6 : QuotientModel.checkInverseRow inverse4 minor4 6 = true := by
  decide +kernel

theorem row2223t4_7 : QuotientModel.checkInverseRow inverse4 minor4 7 = true := by
  decide +kernel

theorem row2223t4_8 : QuotientModel.checkInverseRow inverse4 minor4 8 = true := by
  decide +kernel

theorem row2223t4_9 : QuotientModel.checkInverseRow inverse4 minor4 9 = true := by
  decide +kernel

theorem row2223t4_10 : QuotientModel.checkInverseRow inverse4 minor4 10 = true := by
  decide +kernel

theorem row2223t4_11 : QuotientModel.checkInverseRow inverse4 minor4 11 = true := by
  decide +kernel

theorem row2223t4_12 : QuotientModel.checkInverseRow inverse4 minor4 12 = true := by
  decide +kernel

theorem row2223t4_13 : QuotientModel.checkInverseRow inverse4 minor4 13 = true := by
  decide +kernel

theorem row2223t4_14 : QuotientModel.checkInverseRow inverse4 minor4 14 = true := by
  decide +kernel

theorem row2223t4_15 : QuotientModel.checkInverseRow inverse4 minor4 15 = true := by
  decide +kernel

theorem row2223t4_16 : QuotientModel.checkInverseRow inverse4 minor4 16 = true := by
  decide +kernel

theorem f2223_t4_inverse :
    let w := QuotientWitness.f2223_t4
    let X := w.state 20
    let F := w.action [2,2,2,3] 20
    let cols := w.columnPair (b := 20) (by decide) f2223_t4_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse4 minor4 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row2223t4_0
  · exact row2223t4_1
  · exact row2223t4_2
  · exact row2223t4_3
  · exact row2223t4_4
  · exact row2223t4_5
  · exact row2223t4_6
  · exact row2223t4_7
  · exact row2223t4_8
  · exact row2223t4_9
  · exact row2223t4_10
  · exact row2223t4_11
  · exact row2223t4_12
  · exact row2223t4_13
  · exact row2223t4_14
  · exact row2223t4_15
  · exact row2223t4_16

end PrincipalNullity.FiniteChecks

namespace PrincipalNullity

theorem principalMinimum_2223t4_eq_63 : principalMinimum [2,2,2,3,4] = 63 := by
  apply le_antisymm
  · exact principalMinimum_le_of_labelled_witness [2,2,2,3] labels2223 QuotientWitness.f2223_t4 20
      (by decide) (by decide) FiniteChecks.f2223_t4_rows_lt FiniteChecks.f2223_t4_cols_lt
      FiniteChecks.f2223_t4_inverse
  · have lower := principalMinimum_lower [2,2,2,3,4] 4 (by decide)
    have hvalue : [2,2,2,3,4].prod -
        ((∑ i : Fin [2,2,2,3,4].length, ([2,2,2,3,4].get i)^2) - ([2,2,2,3,4].length - 1)) =
          63 := by
      decide +kernel
    exact hvalue ▸ lower

end PrincipalNullity
