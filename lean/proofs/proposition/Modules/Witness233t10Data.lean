import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t10_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t10.order,
      QuotientWitness.f233_t10.row i < 22 := by
  decide +kernel

theorem f233_t10_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t10.order,
      QuotientWitness.f233_t10.col j < 8 * QuotientWitness.f233_t10.t := by
  decide +kernel

namespace Witness233t10

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t10
  let X := w.state 8
  let F := w.action [2,3,3] 8
  let cols := w.columnPair (b := 8) (by decide) f233_t10_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t10.inverse

end Witness233t10
end PrincipalNullity.FiniteChecks
