import QuotientConsumer
import QuotientData223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f223_t1_rows_lt :
    ∀ i : Fin QuotientWitness.f223_t1.order,
      QuotientWitness.f223_t1.row i < 17 := by
  decide +kernel

theorem f223_t1_cols_lt :
    ∀ j : Fin QuotientWitness.f223_t1.order,
      QuotientWitness.f223_t1.col j < 11 * QuotientWitness.f223_t1.t := by
  decide +kernel

theorem f223_t1_inverse :
    let w := QuotientWitness.f223_t1
    let X := w.state 11
    let F := w.action [2,2,3] 11
    let cols := w.columnPair (b := 11) (by decide) f223_t1_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
