import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t8_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t8.order,
      QuotientWitness.f2222_t8.row i < 16 := by
  decide +kernel

theorem f2222_t8_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t8.order,
      QuotientWitness.f2222_t8.col j < 8 * QuotientWitness.f2222_t8.t := by
  decide +kernel

namespace Witness2222t8

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t8
  let X := w.state 8
  let F := w.action [2,2,2,2] 8
  let cols := w.columnPair (b := 8) (by decide) f2222_t8_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t8.inverse

end Witness2222t8
end PrincipalNullity.FiniteChecks
