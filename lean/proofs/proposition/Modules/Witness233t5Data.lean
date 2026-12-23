import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t5_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t5.order,
      QuotientWitness.f233_t5.row i < 22 := by
  decide +kernel

theorem f233_t5_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t5.order,
      QuotientWitness.f233_t5.col j < 13 * QuotientWitness.f233_t5.t := by
  decide +kernel

namespace Witness233t5

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t5
  let X := w.state 13
  let F := w.action [2,3,3] 13
  let cols := w.columnPair (b := 13) (by decide) f233_t5_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t5.inverse

end Witness233t5
end PrincipalNullity.FiniteChecks
