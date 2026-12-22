import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t16_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t16.order,
      QuotientWitness.f233_t16.row i < 22 := by
  decide +kernel

theorem f233_t16_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t16.order,
      QuotientWitness.f233_t16.col j < 2 * QuotientWitness.f233_t16.t := by
  decide +kernel

namespace Witness233t16

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t16
  let X := w.state 2
  let F := w.action [2,3,3] 2
  let cols := w.columnPair (b := 2) (by decide) f233_t16_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t16.inverse

end Witness233t16
end PrincipalNullity.FiniteChecks
