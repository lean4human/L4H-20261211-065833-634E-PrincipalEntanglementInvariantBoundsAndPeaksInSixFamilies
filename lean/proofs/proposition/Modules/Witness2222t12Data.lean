import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t12_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t12.order,
      QuotientWitness.f2222_t12.row i < 16 := by
  decide +kernel

theorem f2222_t12_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t12.order,
      QuotientWitness.f2222_t12.col j < 4 * QuotientWitness.f2222_t12.t := by
  decide +kernel

namespace Witness2222t12

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t12
  let X := w.state 4
  let F := w.action [2,2,2,2] 4
  let cols := w.columnPair (b := 4) (by decide) f2222_t12_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t12.inverse

end Witness2222t12
end PrincipalNullity.FiniteChecks
