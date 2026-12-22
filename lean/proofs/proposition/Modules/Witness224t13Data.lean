import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t13_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t13.order,
      QuotientWitness.f224_t13.row i < 24 := by
  decide +kernel

theorem f224_t13_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t13.order,
      QuotientWitness.f224_t13.col j < 3 * QuotientWitness.f224_t13.t := by
  decide +kernel

namespace Witness224t13

abbrev minor : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t13
  let X := w.state 3
  let F := w.action [2,2,4] 3
  let cols := w.columnPair (b := 3) (by decide) f224_t13_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t13.inverse

end Witness224t13
end PrincipalNullity.FiniteChecks
