import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t10_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t10.order,
      QuotientWitness.f224_t10.row i < 24 := by
  decide +kernel

theorem f224_t10_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t10.order,
      QuotientWitness.f224_t10.col j < 6 * QuotientWitness.f224_t10.t := by
  decide +kernel

private abbrev minor10 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t10
  let X := w.state 6
  let F := w.action [2,2,4] 6
  let cols := w.columnPair (b := 6) (by decide) f224_t10_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

private abbrev inverse10 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t10.inverse

private theorem row10_0 : QuotientModel.checkInverseRow inverse10 minor10 0 = true := by
  decide +kernel

private theorem row10_1 : QuotientModel.checkInverseRow inverse10 minor10 1 = true := by
  decide +kernel

private theorem row10_2 : QuotientModel.checkInverseRow inverse10 minor10 2 = true := by
  decide +kernel

private theorem row10_3 : QuotientModel.checkInverseRow inverse10 minor10 3 = true := by
  decide +kernel

private theorem row10_4 : QuotientModel.checkInverseRow inverse10 minor10 4 = true := by
  decide +kernel

private theorem row10_5 : QuotientModel.checkInverseRow inverse10 minor10 5 = true := by
  decide +kernel

private theorem row10_6 : QuotientModel.checkInverseRow inverse10 minor10 6 = true := by
  decide +kernel

private theorem row10_7 : QuotientModel.checkInverseRow inverse10 minor10 7 = true := by
  decide +kernel

private theorem row10_8 : QuotientModel.checkInverseRow inverse10 minor10 8 = true := by
  decide +kernel

private theorem row10_9 : QuotientModel.checkInverseRow inverse10 minor10 9 = true := by
  decide +kernel

private theorem row10_10 : QuotientModel.checkInverseRow inverse10 minor10 10 = true := by
  decide +kernel

private theorem row10_11 : QuotientModel.checkInverseRow inverse10 minor10 11 = true := by
  decide +kernel

private theorem row10_12 : QuotientModel.checkInverseRow inverse10 minor10 12 = true := by
  decide +kernel

private theorem row10_13 : QuotientModel.checkInverseRow inverse10 minor10 13 = true := by
  decide +kernel

private theorem row10_14 : QuotientModel.checkInverseRow inverse10 minor10 14 = true := by
  decide +kernel

private theorem row10_15 : QuotientModel.checkInverseRow inverse10 minor10 15 = true := by
  decide +kernel

private theorem row10_16 : QuotientModel.checkInverseRow inverse10 minor10 16 = true := by
  decide +kernel

private theorem row10_17 : QuotientModel.checkInverseRow inverse10 minor10 17 = true := by
  decide +kernel

private theorem row10_18 : QuotientModel.checkInverseRow inverse10 minor10 18 = true := by
  decide +kernel

private theorem row10_19 : QuotientModel.checkInverseRow inverse10 minor10 19 = true := by
  decide +kernel

private theorem row10_20 : QuotientModel.checkInverseRow inverse10 minor10 20 = true := by
  decide +kernel

theorem f224_t10_inverse :
    let w := QuotientWitness.f224_t10
    let X := w.state 6
    let F := w.action [2,2,4] 6
    let cols := w.columnPair (b := 6) (by decide) f224_t10_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse10 minor10 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row10_0
  · exact row10_1
  · exact row10_2
  · exact row10_3
  · exact row10_4
  · exact row10_5
  · exact row10_6
  · exact row10_7
  · exact row10_8
  · exact row10_9
  · exact row10_10
  · exact row10_11
  · exact row10_12
  · exact row10_13
  · exact row10_14
  · exact row10_15
  · exact row10_16
  · exact row10_17
  · exact row10_18
  · exact row10_19
  · exact row10_20

end PrincipalNullity.FiniteChecks
