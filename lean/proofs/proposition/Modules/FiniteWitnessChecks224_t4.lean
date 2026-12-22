import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t4_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t4.order,
      QuotientWitness.f224_t4.row i < 24 := by
  decide +kernel

theorem f224_t4_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t4.order,
      QuotientWitness.f224_t4.col j < 12 * QuotientWitness.f224_t4.t := by
  decide +kernel

theorem f224_t4_inverse :
    let w := QuotientWitness.f224_t4
    let X := w.state 12
    let F := w.action [2,2,4] 12
    let cols := w.columnPair (b := 12) (by decide) f224_t4_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
