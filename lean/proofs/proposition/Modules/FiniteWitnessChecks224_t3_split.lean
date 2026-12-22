import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t3_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t3.order,
      QuotientWitness.f224_t3.row i < 24 := by
  decide +kernel

theorem f224_t3_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t3.order,
      QuotientWitness.f224_t3.col j < 13 * QuotientWitness.f224_t3.t := by
  decide +kernel

theorem f224_t3_inverse :
    let w := QuotientWitness.f224_t3
    let X := w.state 13
    let F := w.action [2,2,4] 13
    let cols := w.columnPair (b := 13) (by decide) f224_t3_cols_lt
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  apply QuotientModel.checkInverse_of_rows
  intro i
  change Fin 21 at i
  fin_cases i <;> decide +kernel

end PrincipalNullity.FiniteChecks
