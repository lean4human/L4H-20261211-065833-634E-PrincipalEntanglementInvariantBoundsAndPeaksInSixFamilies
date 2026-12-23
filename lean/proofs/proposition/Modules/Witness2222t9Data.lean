import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t9_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t9.order,
      QuotientWitness.f2222_t9.row i < 16 := by
  decide +kernel

theorem f2222_t9_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t9.order,
      QuotientWitness.f2222_t9.col j < 7 * QuotientWitness.f2222_t9.t := by
  decide +kernel

namespace Witness2222t9

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t9
  let X := w.state 7
  let F := w.action [2,2,2,2] 7
  let cols := w.columnPair (b := 7) (by decide) f2222_t9_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t9.inverse

end Witness2222t9
end PrincipalNullity.FiniteChecks
