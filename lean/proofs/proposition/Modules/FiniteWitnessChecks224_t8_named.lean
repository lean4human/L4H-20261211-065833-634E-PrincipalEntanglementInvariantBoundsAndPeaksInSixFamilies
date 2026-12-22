import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t8_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t8.order,
      QuotientWitness.f224_t8.row i < 24 := by
  decide +kernel

theorem f224_t8_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t8.order,
      QuotientWitness.f224_t8.col j < 8 * QuotientWitness.f224_t8.t := by
  decide +kernel

private abbrev minor8 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t8
  let X := w.state 8
  let F := w.action [2,2,4] 8
  let cols := w.columnPair (b := 8) (by decide) f224_t8_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

private abbrev inverse8 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t8.inverse

private theorem row8_0 : QuotientModel.checkInverseRow inverse8 minor8 0 = true := by
  decide +kernel

private theorem row8_1 : QuotientModel.checkInverseRow inverse8 minor8 1 = true := by
  decide +kernel

private theorem row8_2 : QuotientModel.checkInverseRow inverse8 minor8 2 = true := by
  decide +kernel

private theorem row8_3 : QuotientModel.checkInverseRow inverse8 minor8 3 = true := by
  decide +kernel

private theorem row8_4 : QuotientModel.checkInverseRow inverse8 minor8 4 = true := by
  decide +kernel

private theorem row8_5 : QuotientModel.checkInverseRow inverse8 minor8 5 = true := by
  decide +kernel

private theorem row8_6 : QuotientModel.checkInverseRow inverse8 minor8 6 = true := by
  decide +kernel

private theorem row8_7 : QuotientModel.checkInverseRow inverse8 minor8 7 = true := by
  decide +kernel

private theorem row8_8 : QuotientModel.checkInverseRow inverse8 minor8 8 = true := by
  decide +kernel

private theorem row8_9 : QuotientModel.checkInverseRow inverse8 minor8 9 = true := by
  decide +kernel

private theorem row8_10 : QuotientModel.checkInverseRow inverse8 minor8 10 = true := by
  decide +kernel

private theorem row8_11 : QuotientModel.checkInverseRow inverse8 minor8 11 = true := by
  decide +kernel

private theorem row8_12 : QuotientModel.checkInverseRow inverse8 minor8 12 = true := by
  decide +kernel

private theorem row8_13 : QuotientModel.checkInverseRow inverse8 minor8 13 = true := by
  decide +kernel

private theorem row8_14 : QuotientModel.checkInverseRow inverse8 minor8 14 = true := by
  decide +kernel

private theorem row8_15 : QuotientModel.checkInverseRow inverse8 minor8 15 = true := by
  decide +kernel

private theorem row8_16 : QuotientModel.checkInverseRow inverse8 minor8 16 = true := by
  decide +kernel

private theorem row8_17 : QuotientModel.checkInverseRow inverse8 minor8 17 = true := by
  decide +kernel

private theorem row8_18 : QuotientModel.checkInverseRow inverse8 minor8 18 = true := by
  decide +kernel

private theorem row8_19 : QuotientModel.checkInverseRow inverse8 minor8 19 = true := by
  decide +kernel

private theorem row8_20 : QuotientModel.checkInverseRow inverse8 minor8 20 = true := by
  decide +kernel

theorem f224_t8_inverse :
    let w := QuotientWitness.f224_t8
    let X := w.state 8
    let F := w.action [2,2,4] 8
    let cols := w.columnPair (b := 8) (by decide) f224_t8_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse8 minor8 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row8_0
  · exact row8_1
  · exact row8_2
  · exact row8_3
  · exact row8_4
  · exact row8_5
  · exact row8_6
  · exact row8_7
  · exact row8_8
  · exact row8_9
  · exact row8_10
  · exact row8_11
  · exact row8_12
  · exact row8_13
  · exact row8_14
  · exact row8_15
  · exact row8_16
  · exact row8_17
  · exact row8_18
  · exact row8_19
  · exact row8_20

end PrincipalNullity.FiniteChecks
