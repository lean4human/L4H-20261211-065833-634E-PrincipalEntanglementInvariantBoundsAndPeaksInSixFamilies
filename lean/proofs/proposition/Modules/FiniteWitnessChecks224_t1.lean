import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t1_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t1.order,
      QuotientWitness.f224_t1.row i < 24 := by
  decide +kernel

theorem f224_t1_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t1.order,
      QuotientWitness.f224_t1.col j < 15 * QuotientWitness.f224_t1.t := by
  decide +kernel

theorem f224_t1_inverse :
    let w := QuotientWitness.f224_t1
    let X := w.state 15
    let F := w.action [2,2,4] 15
    let cols := w.columnPair (b := 15) (by decide) f224_t1_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
