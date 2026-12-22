import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t2_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t2.order,
      QuotientWitness.f224_t2.row i < 24 := by
  decide +kernel

theorem f224_t2_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t2.order,
      QuotientWitness.f224_t2.col j < 14 * QuotientWitness.f224_t2.t := by
  decide +kernel

theorem f224_t2_inverse :
    let w := QuotientWitness.f224_t2
    let X := w.state 14
    let F := w.action [2,2,4] 14
    let cols := w.columnPair (b := 14) (by decide) f224_t2_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  apply QuotientModel.checkInverse_of_rows
  intro i
  change Fin 21 at i
  fin_cases i <;> decide +kernel

end PrincipalNullity.FiniteChecks
