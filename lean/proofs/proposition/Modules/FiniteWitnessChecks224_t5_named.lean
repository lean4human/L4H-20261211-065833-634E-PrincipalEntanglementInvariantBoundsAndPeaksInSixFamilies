import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t5_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t5.order,
      QuotientWitness.f224_t5.row i < 24 := by
  decide +kernel

theorem f224_t5_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t5.order,
      QuotientWitness.f224_t5.col j < 11 * QuotientWitness.f224_t5.t := by
  decide +kernel

private abbrev minor5 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t5
  let X := w.state 11
  let F := w.action [2,2,4] 11
  let cols := w.columnPair (b := 11) (by decide) f224_t5_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

private abbrev inverse5 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t5.inverse

private theorem row5_0 : QuotientModel.checkInverseRow inverse5 minor5 0 = true := by
  decide +kernel

private theorem row5_1 : QuotientModel.checkInverseRow inverse5 minor5 1 = true := by
  decide +kernel

private theorem row5_2 : QuotientModel.checkInverseRow inverse5 minor5 2 = true := by
  decide +kernel

private theorem row5_3 : QuotientModel.checkInverseRow inverse5 minor5 3 = true := by
  decide +kernel

private theorem row5_4 : QuotientModel.checkInverseRow inverse5 minor5 4 = true := by
  decide +kernel

private theorem row5_5 : QuotientModel.checkInverseRow inverse5 minor5 5 = true := by
  decide +kernel

private theorem row5_6 : QuotientModel.checkInverseRow inverse5 minor5 6 = true := by
  decide +kernel

private theorem row5_7 : QuotientModel.checkInverseRow inverse5 minor5 7 = true := by
  decide +kernel

private theorem row5_8 : QuotientModel.checkInverseRow inverse5 minor5 8 = true := by
  decide +kernel

private theorem row5_9 : QuotientModel.checkInverseRow inverse5 minor5 9 = true := by
  decide +kernel

private theorem row5_10 : QuotientModel.checkInverseRow inverse5 minor5 10 = true := by
  decide +kernel

private theorem row5_11 : QuotientModel.checkInverseRow inverse5 minor5 11 = true := by
  decide +kernel

private theorem row5_12 : QuotientModel.checkInverseRow inverse5 minor5 12 = true := by
  decide +kernel

private theorem row5_13 : QuotientModel.checkInverseRow inverse5 minor5 13 = true := by
  decide +kernel

private theorem row5_14 : QuotientModel.checkInverseRow inverse5 minor5 14 = true := by
  decide +kernel

private theorem row5_15 : QuotientModel.checkInverseRow inverse5 minor5 15 = true := by
  decide +kernel

private theorem row5_16 : QuotientModel.checkInverseRow inverse5 minor5 16 = true := by
  decide +kernel

private theorem row5_17 : QuotientModel.checkInverseRow inverse5 minor5 17 = true := by
  decide +kernel

private theorem row5_18 : QuotientModel.checkInverseRow inverse5 minor5 18 = true := by
  decide +kernel

private theorem row5_19 : QuotientModel.checkInverseRow inverse5 minor5 19 = true := by
  decide +kernel

private theorem row5_20 : QuotientModel.checkInverseRow inverse5 minor5 20 = true := by
  decide +kernel

theorem f224_t5_inverse :
    let w := QuotientWitness.f224_t5
    let X := w.state 11
    let F := w.action [2,2,4] 11
    let cols := w.columnPair (b := 11) (by decide) f224_t5_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse5 minor5 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row5_0
  · exact row5_1
  · exact row5_2
  · exact row5_3
  · exact row5_4
  · exact row5_5
  · exact row5_6
  · exact row5_7
  · exact row5_8
  · exact row5_9
  · exact row5_10
  · exact row5_11
  · exact row5_12
  · exact row5_13
  · exact row5_14
  · exact row5_15
  · exact row5_16
  · exact row5_17
  · exact row5_18
  · exact row5_19
  · exact row5_20

end PrincipalNullity.FiniteChecks
