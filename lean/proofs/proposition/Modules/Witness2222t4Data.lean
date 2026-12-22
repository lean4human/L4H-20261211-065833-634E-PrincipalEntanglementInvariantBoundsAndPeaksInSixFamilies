import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t4_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t4.order,
      QuotientWitness.f2222_t4.row i < 16 := by
  decide +kernel

theorem f2222_t4_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t4.order,
      QuotientWitness.f2222_t4.col j < 12 * QuotientWitness.f2222_t4.t := by
  decide +kernel

namespace Witness2222t4

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t4
  let X := w.state 12
  let F := w.action [2,2,2,2] 12
  let cols := w.columnPair (b := 12) (by decide) f2222_t4_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t4.inverse

end Witness2222t4
end PrincipalNullity.FiniteChecks
