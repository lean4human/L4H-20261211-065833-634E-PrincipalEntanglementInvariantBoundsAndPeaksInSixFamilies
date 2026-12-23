import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t11_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t11.order,
      QuotientWitness.f224_t11.row i < 24 := by
  decide +kernel

theorem f224_t11_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t11.order,
      QuotientWitness.f224_t11.col j < 5 * QuotientWitness.f224_t11.t := by
  decide +kernel

private abbrev minor11 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t11
  let X := w.state 5
  let F := w.action [2,2,4] 5
  let cols := w.columnPair (b := 5) (by decide) f224_t11_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

private abbrev inverse11 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t11.inverse

private theorem row11_0 : QuotientModel.checkInverseRow inverse11 minor11 0 = true := by
  decide +kernel

private theorem row11_1 : QuotientModel.checkInverseRow inverse11 minor11 1 = true := by
  decide +kernel

private theorem row11_2 : QuotientModel.checkInverseRow inverse11 minor11 2 = true := by
  decide +kernel

private theorem row11_3 : QuotientModel.checkInverseRow inverse11 minor11 3 = true := by
  decide +kernel

private theorem row11_4 : QuotientModel.checkInverseRow inverse11 minor11 4 = true := by
  decide +kernel

private theorem row11_5 : QuotientModel.checkInverseRow inverse11 minor11 5 = true := by
  decide +kernel

private theorem row11_6 : QuotientModel.checkInverseRow inverse11 minor11 6 = true := by
  decide +kernel

private theorem row11_7 : QuotientModel.checkInverseRow inverse11 minor11 7 = true := by
  decide +kernel

private theorem row11_8 : QuotientModel.checkInverseRow inverse11 minor11 8 = true := by
  decide +kernel

private theorem row11_9 : QuotientModel.checkInverseRow inverse11 minor11 9 = true := by
  decide +kernel

private theorem row11_10 : QuotientModel.checkInverseRow inverse11 minor11 10 = true := by
  decide +kernel

private theorem row11_11 : QuotientModel.checkInverseRow inverse11 minor11 11 = true := by
  decide +kernel

private theorem row11_12 : QuotientModel.checkInverseRow inverse11 minor11 12 = true := by
  decide +kernel

private theorem row11_13 : QuotientModel.checkInverseRow inverse11 minor11 13 = true := by
  decide +kernel

private theorem row11_14 : QuotientModel.checkInverseRow inverse11 minor11 14 = true := by
  decide +kernel

private theorem row11_15 : QuotientModel.checkInverseRow inverse11 minor11 15 = true := by
  decide +kernel

private theorem row11_16 : QuotientModel.checkInverseRow inverse11 minor11 16 = true := by
  decide +kernel

private theorem row11_17 : QuotientModel.checkInverseRow inverse11 minor11 17 = true := by
  decide +kernel

private theorem row11_18 : QuotientModel.checkInverseRow inverse11 minor11 18 = true := by
  decide +kernel

private theorem row11_19 : QuotientModel.checkInverseRow inverse11 minor11 19 = true := by
  decide +kernel

private theorem row11_20 : QuotientModel.checkInverseRow inverse11 minor11 20 = true := by
  decide +kernel

theorem f224_t11_inverse :
    let w := QuotientWitness.f224_t11
    let X := w.state 5
    let F := w.action [2,2,4] 5
    let cols := w.columnPair (b := 5) (by decide) f224_t11_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse11 minor11 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row11_0
  · exact row11_1
  · exact row11_2
  · exact row11_3
  · exact row11_4
  · exact row11_5
  · exact row11_6
  · exact row11_7
  · exact row11_8
  · exact row11_9
  · exact row11_10
  · exact row11_11
  · exact row11_12
  · exact row11_13
  · exact row11_14
  · exact row11_15
  · exact row11_16
  · exact row11_17
  · exact row11_18
  · exact row11_19
  · exact row11_20

end PrincipalNullity.FiniteChecks
