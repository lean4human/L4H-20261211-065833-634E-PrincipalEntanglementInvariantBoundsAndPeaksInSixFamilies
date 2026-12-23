import QuotientConsumer
import QuotientData223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f223_t5_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t5.order,
      QuotientWitness.f223_t5.row i < 17 := by
  decide +kernel

theorem f223_t5_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t5.order,
      QuotientWitness.f223_t5.col j < 7 * QuotientWitness.f223_t5.t := by
  decide +kernel

theorem f223_t5_inverse :
    let w := QuotientWitness.f223_t5
    let X := w.state 7
    let F := w.action [2,2,3] 7
    let cols := w.columnPair (b := 7) (by decide) f223_t5_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f223_t6_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t6.order,
      QuotientWitness.f223_t6.row i < 17 := by
  decide +kernel

theorem f223_t6_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t6.order,
      QuotientWitness.f223_t6.col j < 6 * QuotientWitness.f223_t6.t := by
  decide +kernel

theorem f223_t6_inverse :
    let w := QuotientWitness.f223_t6
    let X := w.state 6
    let F := w.action [2,2,3] 6
    let cols := w.columnPair (b := 6) (by decide) f223_t6_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f223_t7_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t7.order,
      QuotientWitness.f223_t7.row i < 17 := by
  decide +kernel

theorem f223_t7_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t7.order,
      QuotientWitness.f223_t7.col j < 5 * QuotientWitness.f223_t7.t := by
  decide +kernel

theorem f223_t7_inverse :
    let w := QuotientWitness.f223_t7
    let X := w.state 5
    let F := w.action [2,2,3] 5
    let cols := w.columnPair (b := 5) (by decide) f223_t7_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f223_t8_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t8.order,
      QuotientWitness.f223_t8.row i < 17 := by
  decide +kernel

theorem f223_t8_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t8.order,
      QuotientWitness.f223_t8.col j < 4 * QuotientWitness.f223_t8.t := by
  decide +kernel

theorem f223_t8_inverse :
    let w := QuotientWitness.f223_t8
    let X := w.state 4
    let F := w.action [2,2,3] 4
    let cols := w.columnPair (b := 4) (by decide) f223_t8_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
