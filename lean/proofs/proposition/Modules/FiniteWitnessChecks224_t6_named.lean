import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t6_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t6.order,
      QuotientWitness.f224_t6.row i < 24 := by
  decide +kernel

theorem f224_t6_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t6.order,
      QuotientWitness.f224_t6.col j < 10 * QuotientWitness.f224_t6.t := by
  decide +kernel

private abbrev minor6 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t6
  let X := w.state 10
  let F := w.action [2,2,4] 10
  let cols := w.columnPair (b := 10) (by decide) f224_t6_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

private abbrev inverse6 : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t6.inverse

private theorem row6_0 : QuotientModel.checkInverseRow inverse6 minor6 0 = true := by
  decide +kernel

private theorem row6_1 : QuotientModel.checkInverseRow inverse6 minor6 1 = true := by
  decide +kernel

private theorem row6_2 : QuotientModel.checkInverseRow inverse6 minor6 2 = true := by
  decide +kernel

private theorem row6_3 : QuotientModel.checkInverseRow inverse6 minor6 3 = true := by
  decide +kernel

private theorem row6_4 : QuotientModel.checkInverseRow inverse6 minor6 4 = true := by
  decide +kernel

private theorem row6_5 : QuotientModel.checkInverseRow inverse6 minor6 5 = true := by
  decide +kernel

private theorem row6_6 : QuotientModel.checkInverseRow inverse6 minor6 6 = true := by
  decide +kernel

private theorem row6_7 : QuotientModel.checkInverseRow inverse6 minor6 7 = true := by
  decide +kernel

private theorem row6_8 : QuotientModel.checkInverseRow inverse6 minor6 8 = true := by
  decide +kernel

private theorem row6_9 : QuotientModel.checkInverseRow inverse6 minor6 9 = true := by
  decide +kernel

private theorem row6_10 : QuotientModel.checkInverseRow inverse6 minor6 10 = true := by
  decide +kernel

private theorem row6_11 : QuotientModel.checkInverseRow inverse6 minor6 11 = true := by
  decide +kernel

private theorem row6_12 : QuotientModel.checkInverseRow inverse6 minor6 12 = true := by
  decide +kernel

private theorem row6_13 : QuotientModel.checkInverseRow inverse6 minor6 13 = true := by
  decide +kernel

private theorem row6_14 : QuotientModel.checkInverseRow inverse6 minor6 14 = true := by
  decide +kernel

private theorem row6_15 : QuotientModel.checkInverseRow inverse6 minor6 15 = true := by
  decide +kernel

private theorem row6_16 : QuotientModel.checkInverseRow inverse6 minor6 16 = true := by
  decide +kernel

private theorem row6_17 : QuotientModel.checkInverseRow inverse6 minor6 17 = true := by
  decide +kernel

private theorem row6_18 : QuotientModel.checkInverseRow inverse6 minor6 18 = true := by
  decide +kernel

private theorem row6_19 : QuotientModel.checkInverseRow inverse6 minor6 19 = true := by
  decide +kernel

private theorem row6_20 : QuotientModel.checkInverseRow inverse6 minor6 20 = true := by
  decide +kernel

theorem f224_t6_inverse :
    let w := QuotientWitness.f224_t6
    let X := w.state 10
    let F := w.action [2,2,4] 10
    let cols := w.columnPair (b := 10) (by decide) f224_t6_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  change QuotientModel.checkInverse inverse6 minor6 = true
  apply QuotientModel.checkInverse_of_rows
  intro i
  fin_cases i
  · exact row6_0
  · exact row6_1
  · exact row6_2
  · exact row6_3
  · exact row6_4
  · exact row6_5
  · exact row6_6
  · exact row6_7
  · exact row6_8
  · exact row6_9
  · exact row6_10
  · exact row6_11
  · exact row6_12
  · exact row6_13
  · exact row6_14
  · exact row6_15
  · exact row6_16
  · exact row6_17
  · exact row6_18
  · exact row6_19
  · exact row6_20

end PrincipalNullity.FiniteChecks
