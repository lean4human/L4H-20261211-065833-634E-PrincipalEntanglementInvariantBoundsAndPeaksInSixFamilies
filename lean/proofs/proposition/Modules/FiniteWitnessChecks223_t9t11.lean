import QuotientConsumer
import QuotientData223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f223_t9_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t9.order,
      QuotientWitness.f223_t9.row i < 17 := by
  decide +kernel

theorem f223_t9_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t9.order,
      QuotientWitness.f223_t9.col j < 3 * QuotientWitness.f223_t9.t := by
  decide +kernel

theorem f223_t9_inverse :
    let w := QuotientWitness.f223_t9
    let X := w.state 3
    let F := w.action [2,2,3] 3
    let cols := w.columnPair (b := 3) (by decide) f223_t9_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f223_t10_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t10.order,
      QuotientWitness.f223_t10.row i < 17 := by
  decide +kernel

theorem f223_t10_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t10.order,
      QuotientWitness.f223_t10.col j < 2 * QuotientWitness.f223_t10.t := by
  decide +kernel

theorem f223_t10_inverse :
    let w := QuotientWitness.f223_t10
    let X := w.state 2
    let F := w.action [2,2,3] 2
    let cols := w.columnPair (b := 2) (by decide) f223_t10_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f223_t11_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t11.order,
      QuotientWitness.f223_t11.row i < 17 := by
  decide +kernel

theorem f223_t11_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t11.order,
      QuotientWitness.f223_t11.col j < 1 * QuotientWitness.f223_t11.t := by
  decide +kernel

theorem f223_t11_inverse :
    let w := QuotientWitness.f223_t11
    let X := w.state 1
    let F := w.action [2,2,3] 1
    let cols := w.columnPair (b := 1) (by decide) f223_t11_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
