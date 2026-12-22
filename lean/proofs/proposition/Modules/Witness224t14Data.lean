import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t14_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t14.order,
      QuotientWitness.f224_t14.row i < 24 := by
  decide +kernel

theorem f224_t14_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t14.order,
      QuotientWitness.f224_t14.col j < 2 * QuotientWitness.f224_t14.t := by
  decide +kernel

namespace Witness224t14

abbrev minor : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t14
  let X := w.state 2
  let F := w.action [2,2,4] 2
  let cols := w.columnPair (b := 2) (by decide) f224_t14_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t14.inverse

end Witness224t14
end PrincipalNullity.FiniteChecks
