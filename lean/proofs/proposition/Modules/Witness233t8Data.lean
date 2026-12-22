import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t8_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t8.order,
      QuotientWitness.f233_t8.row i < 22 := by
  decide +kernel

theorem f233_t8_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t8.order,
      QuotientWitness.f233_t8.col j < 10 * QuotientWitness.f233_t8.t := by
  decide +kernel

namespace Witness233t8

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t8
  let X := w.state 10
  let F := w.action [2,3,3] 10
  let cols := w.columnPair (b := 10) (by decide) f233_t8_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t8.inverse

end Witness233t8
end PrincipalNullity.FiniteChecks
