import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t7_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t7.order,
      QuotientWitness.f224_t7.row i < 24 := by
  decide +kernel

theorem f224_t7_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t7.order,
      QuotientWitness.f224_t7.col j < 9 * QuotientWitness.f224_t7.t := by
  decide +kernel

private abbrev minor7 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t7
  let X := w.state 9
  let F := w.action [2,2,4] 9
  let cols := w.columnPair (b := 9) (by decide) f224_t7_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

private abbrev inverse7 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t7.inverse

private theorem row7_0 : QuotientModel.checkInverseRow inverse7 minor7 0 = true := by
  decide +kernel

private theorem row7_1 : QuotientModel.checkInverseRow inverse7 minor7 1 = true := by
  decide +kernel

private theorem row7_2 : QuotientModel.checkInverseRow inverse7 minor7 2 = true := by
  decide +kernel

private theorem row7_3 : QuotientModel.checkInverseRow inverse7 minor7 3 = true := by
  decide +kernel

private theorem row7_4 : QuotientModel.checkInverseRow inverse7 minor7 4 = true := by
  decide +kernel

private theorem row7_5 : QuotientModel.checkInverseRow inverse7 minor7 5 = true := by
  decide +kernel

private theorem row7_6 : QuotientModel.checkInverseRow inverse7 minor7 6 = true := by
  decide +kernel

private theorem row7_7 : QuotientModel.checkInverseRow inverse7 minor7 7 = true := by
  decide +kernel

private theorem row7_8 : QuotientModel.checkInverseRow inverse7 minor7 8 = true := by
  decide +kernel

private theorem row7_9 : QuotientModel.checkInverseRow inverse7 minor7 9 = true := by
  decide +kernel

private theorem row7_10 : QuotientModel.checkInverseRow inverse7 minor7 10 = true := by
  decide +kernel

private theorem row7_11 : QuotientModel.checkInverseRow inverse7 minor7 11 = true := by
  decide +kernel

private theorem row7_12 : QuotientModel.checkInverseRow inverse7 minor7 12 = true := by
  decide +kernel

private theorem row7_13 : QuotientModel.checkInverseRow inverse7 minor7 13 = true := by
  decide +kernel

private theorem row7_14 : QuotientModel.checkInverseRow inverse7 minor7 14 = true := by
  decide +kernel

private theorem row7_15 : QuotientModel.checkInverseRow inverse7 minor7 15 = true := by
  decide +kernel

private theorem row7_16 : QuotientModel.checkInverseRow inverse7 minor7 16 = true := by
  decide +kernel

private theorem row7_17 : QuotientModel.checkInverseRow inverse7 minor7 17 = true := by
  decide +kernel

private theorem row7_18 : QuotientModel.checkInverseRow inverse7 minor7 18 = true := by
  decide +kernel

private theorem row7_19 : QuotientModel.checkInverseRow inverse7 minor7 19 = true := by
  decide +kernel

private theorem row7_20 : QuotientModel.checkInverseRow inverse7 minor7 20 = true := by
  decide +kernel

theorem f224_t7_inverse :
    let w := QuotientWitness.f224_t7
    let X := w.state 9
    let F := w.action [2,2,4] 9
    let cols := w.columnPair (b := 9) (by decide) f224_t7_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse7 minor7 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row7_0
  · exact row7_1
  · exact row7_2
  · exact row7_3
  · exact row7_4
  · exact row7_5
  · exact row7_6
  · exact row7_7
  · exact row7_8
  · exact row7_9
  · exact row7_10
  · exact row7_11
  · exact row7_12
  · exact row7_13
  · exact row7_14
  · exact row7_15
  · exact row7_16
  · exact row7_17
  · exact row7_18
  · exact row7_19
  · exact row7_20

end PrincipalNullity.FiniteChecks
