import QuotientConsumer
import QuotientData222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks
theorem f222_t3_rows_lt :
    ∀ i : Fin QuotientWitness.f222_t3.order,
      QuotientWitness.f222_t3.row i < 12 := by
  decide +kernel

theorem f222_t3_cols_lt :
    ∀ j : Fin QuotientWitness.f222_t3.order,
      QuotientWitness.f222_t3.col j < 5 * QuotientWitness.f222_t3.t := by
  decide +kernel

theorem f222_t3_inverse :
    let w := QuotientWitness.f222_t3
    let X := w.state 5
    let F := w.action [2,2,2] 5
    let cols := w.columnPair (b := 5) (by decide) f222_t3_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f222_t4_rows_lt :
    ∀ i : Fin QuotientWitness.f222_t4.order,
      QuotientWitness.f222_t4.row i < 12 := by
  decide +kernel

theorem f222_t4_cols_lt :
    ∀ j : Fin QuotientWitness.f222_t4.order,
      QuotientWitness.f222_t4.col j < 4 * QuotientWitness.f222_t4.t := by
  decide +kernel

theorem f222_t4_inverse :
    let w := QuotientWitness.f222_t4
    let X := w.state 4
    let F := w.action [2,2,2] 4
    let cols := w.columnPair (b := 4) (by decide) f222_t4_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
