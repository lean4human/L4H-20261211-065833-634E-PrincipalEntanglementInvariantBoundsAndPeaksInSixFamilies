import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t12_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t12.order,
      QuotientWitness.f224_t12.row i < 24 := by
  decide +kernel

theorem f224_t12_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t12.order,
      QuotientWitness.f224_t12.col j < 4 * QuotientWitness.f224_t12.t := by
  decide +kernel

namespace Witness224t12

abbrev minor : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  let w := QuotientWitness.f224_t12
  let X := w.state 4
  let F := w.action [2,2,4] 4
  let cols := w.columnPair (b := 4) (by decide) f224_t12_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 21) (Fin 21) (ZMod 101) :=
  QuotientWitness.f224_t12.inverse

end Witness224t12
end PrincipalNullity.FiniteChecks
