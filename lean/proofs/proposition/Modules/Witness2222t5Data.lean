import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t5_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t5.order,
      QuotientWitness.f2222_t5.row i < 16 := by
  decide +kernel

theorem f2222_t5_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t5.order,
      QuotientWitness.f2222_t5.col j < 11 * QuotientWitness.f2222_t5.t := by
  decide +kernel

namespace Witness2222t5

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t5
  let X := w.state 11
  let F := w.action [2,2,2,2] 11
  let cols := w.columnPair (b := 11) (by decide) f2222_t5_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t5.inverse

end Witness2222t5
end PrincipalNullity.FiniteChecks
