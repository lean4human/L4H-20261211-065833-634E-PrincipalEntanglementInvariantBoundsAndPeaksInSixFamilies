import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t12_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t12.order,
      QuotientWitness.f233_t12.row i < 22 := by
  decide +kernel

theorem f233_t12_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t12.order,
      QuotientWitness.f233_t12.col j < 6 * QuotientWitness.f233_t12.t := by
  decide +kernel

namespace Witness233t12

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t12
  let X := w.state 6
  let F := w.action [2,3,3] 6
  let cols := w.columnPair (b := 6) (by decide) f233_t12_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t12.inverse

end Witness233t12
end PrincipalNullity.FiniteChecks
