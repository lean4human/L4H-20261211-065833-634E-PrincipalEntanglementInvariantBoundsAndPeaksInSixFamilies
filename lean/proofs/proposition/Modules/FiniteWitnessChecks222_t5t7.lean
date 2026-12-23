import QuotientConsumer
import QuotientData222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f222_t5_rows_lt :
    ∀ i : Fin QuotientWitness.f222_t5.order,
      QuotientWitness.f222_t5.row i < 12 := by
  decide +kernel

theorem f222_t5_cols_lt :
    ∀ j : Fin QuotientWitness.f222_t5.order,
      QuotientWitness.f222_t5.col j < 3 * QuotientWitness.f222_t5.t := by
  decide +kernel

theorem f222_t5_inverse :
    let w := QuotientWitness.f222_t5
    let X := w.state 3
    let F := w.action [2,2,2] 3
    let cols := w.columnPair (b := 3) (by decide) f222_t5_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f222_t6_rows_lt :
    ∀ i : Fin QuotientWitness.f222_t6.order,
      QuotientWitness.f222_t6.row i < 12 := by
  decide +kernel

theorem f222_t6_cols_lt :
    ∀ j : Fin QuotientWitness.f222_t6.order,
      QuotientWitness.f222_t6.col j < 2 * QuotientWitness.f222_t6.t := by
  decide +kernel

theorem f222_t6_inverse :
    let w := QuotientWitness.f222_t6
    let X := w.state 2
    let F := w.action [2,2,2] 2
    let cols := w.columnPair (b := 2) (by decide) f222_t6_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem f222_t7_rows_lt :
    ∀ i : Fin QuotientWitness.f222_t7.order,
      QuotientWitness.f222_t7.row i < 12 := by
  decide +kernel

theorem f222_t7_cols_lt :
    ∀ j : Fin QuotientWitness.f222_t7.order,
      QuotientWitness.f222_t7.col j < 1 * QuotientWitness.f222_t7.t := by
  decide +kernel

theorem f222_t7_inverse :
    let w := QuotientWitness.f222_t7
    let X := w.state 1
    let F := w.action [2,2,2] 1
    let cols := w.columnPair (b := 1) (by decide) f222_t7_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

end PrincipalNullity.FiniteChecks
