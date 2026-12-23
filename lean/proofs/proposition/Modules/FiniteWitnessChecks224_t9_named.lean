import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t9_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t9.order,
      QuotientWitness.f224_t9.row i < 24 := by
  decide +kernel

theorem f224_t9_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t9.order,
      QuotientWitness.f224_t9.col j < 7 * QuotientWitness.f224_t9.t := by
  decide +kernel

private abbrev minor9 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t9
  let X := w.state 7
  let F := w.action [2,2,4] 7
  let cols := w.columnPair (b := 7) (by decide) f224_t9_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

private abbrev inverse9 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t9.inverse

private theorem row9_0 : QuotientModel.checkInverseRow inverse9 minor9 0 = true := by
  decide +kernel

private theorem row9_1 : QuotientModel.checkInverseRow inverse9 minor9 1 = true := by
  decide +kernel

private theorem row9_2 : QuotientModel.checkInverseRow inverse9 minor9 2 = true := by
  decide +kernel

private theorem row9_3 : QuotientModel.checkInverseRow inverse9 minor9 3 = true := by
  decide +kernel

private theorem row9_4 : QuotientModel.checkInverseRow inverse9 minor9 4 = true := by
  decide +kernel

private theorem row9_5 : QuotientModel.checkInverseRow inverse9 minor9 5 = true := by
  decide +kernel

private theorem row9_6 : QuotientModel.checkInverseRow inverse9 minor9 6 = true := by
  decide +kernel

private theorem row9_7 : QuotientModel.checkInverseRow inverse9 minor9 7 = true := by
  decide +kernel

private theorem row9_8 : QuotientModel.checkInverseRow inverse9 minor9 8 = true := by
  decide +kernel

private theorem row9_9 : QuotientModel.checkInverseRow inverse9 minor9 9 = true := by
  decide +kernel

private theorem row9_10 : QuotientModel.checkInverseRow inverse9 minor9 10 = true := by
  decide +kernel

private theorem row9_11 : QuotientModel.checkInverseRow inverse9 minor9 11 = true := by
  decide +kernel

private theorem row9_12 : QuotientModel.checkInverseRow inverse9 minor9 12 = true := by
  decide +kernel

private theorem row9_13 : QuotientModel.checkInverseRow inverse9 minor9 13 = true := by
  decide +kernel

private theorem row9_14 : QuotientModel.checkInverseRow inverse9 minor9 14 = true := by
  decide +kernel

private theorem row9_15 : QuotientModel.checkInverseRow inverse9 minor9 15 = true := by
  decide +kernel

private theorem row9_16 : QuotientModel.checkInverseRow inverse9 minor9 16 = true := by
  decide +kernel

private theorem row9_17 : QuotientModel.checkInverseRow inverse9 minor9 17 = true := by
  decide +kernel

private theorem row9_18 : QuotientModel.checkInverseRow inverse9 minor9 18 = true := by
  decide +kernel

private theorem row9_19 : QuotientModel.checkInverseRow inverse9 minor9 19 = true := by
  decide +kernel

private theorem row9_20 : QuotientModel.checkInverseRow inverse9 minor9 20 = true := by
  decide +kernel

theorem f224_t9_inverse :
    let w := QuotientWitness.f224_t9
    let X := w.state 7
    let F := w.action [2,2,4] 7
    let cols := w.columnPair (b := 7) (by decide) f224_t9_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse9 minor9 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row9_0
  · exact row9_1
  · exact row9_2
  · exact row9_3
  · exact row9_4
  · exact row9_5
  · exact row9_6
  · exact row9_7
  · exact row9_8
  · exact row9_9
  · exact row9_10
  · exact row9_11
  · exact row9_12
  · exact row9_13
  · exact row9_14
  · exact row9_15
  · exact row9_16
  · exact row9_17
  · exact row9_18
  · exact row9_19
  · exact row9_20

end PrincipalNullity.FiniteChecks
