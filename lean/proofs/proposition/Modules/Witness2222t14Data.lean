import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t14_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t14.order,
      QuotientWitness.f2222_t14.row i < 16 := by
  decide +kernel

theorem f2222_t14_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t14.order,
      QuotientWitness.f2222_t14.col j < 2 * QuotientWitness.f2222_t14.t := by
  decide +kernel

namespace Witness2222t14

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t14
  let X := w.state 2
  let F := w.action [2,2,2,2] 2
  let cols := w.columnPair (b := 2) (by decide) f2222_t14_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t14.inverse

end Witness2222t14
end PrincipalNullity.FiniteChecks
