import QuotientConsumer
import QuotientData222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f222_t2_rows_lt :
    ∀ i : Fin QuotientWitness.f222_t2.order,
      QuotientWitness.f222_t2.row i < 12 := by
  decide +kernel

theorem f222_t2_cols_lt :
    ∀ j : Fin QuotientWitness.f222_t2.order,
      QuotientWitness.f222_t2.col j < 6 * QuotientWitness.f222_t2.t := by
  decide +kernel

theorem f222_t2_inverse :
    let w := QuotientWitness.f222_t2
    let X := w.state 6
    let F := w.action [2,2,2] 6
    let cols := w.columnPair (b := 6) (by decide) f222_t2_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
