import QuotientConsumer
import QuotientData223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f223_t2_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t2.order,
      QuotientWitness.f223_t2.row i < 17 := by
  decide +kernel

theorem f223_t2_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t2.order,
      QuotientWitness.f223_t2.col j < 10 * QuotientWitness.f223_t2.t := by
  decide +kernel

theorem f223_t2_inverse :
    let w := QuotientWitness.f223_t2
    let X := w.state 10
    let F := w.action [2,2,3] 10
    let cols := w.columnPair (b := 10) (by decide) f223_t2_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f223_t3_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t3.order,
      QuotientWitness.f223_t3.row i < 17 := by
  decide +kernel

theorem f223_t3_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t3.order,
      QuotientWitness.f223_t3.col j < 9 * QuotientWitness.f223_t3.t := by
  decide +kernel

theorem f223_t3_inverse :
    let w := QuotientWitness.f223_t3
    let X := w.state 9
    let F := w.action [2,2,3] 9
    let cols := w.columnPair (b := 9) (by decide) f223_t3_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f223_t4_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t4.order,
      QuotientWitness.f223_t4.row i < 17 := by
  decide +kernel

theorem f223_t4_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t4.order,
      QuotientWitness.f223_t4.col j < 8 * QuotientWitness.f223_t4.t := by
  decide +kernel

theorem f223_t4_inverse :
    let w := QuotientWitness.f223_t4
    let X := w.state 8
    let F := w.action [2,2,3] 8
    let cols := w.columnPair (b := 8) (by decide) f223_t4_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
