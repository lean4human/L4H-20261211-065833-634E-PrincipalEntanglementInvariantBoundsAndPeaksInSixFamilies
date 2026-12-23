import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t11_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t11.order,
      QuotientWitness.f233_t11.row i < 22 := by
  decide +kernel

theorem f233_t11_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t11.order,
      QuotientWitness.f233_t11.col j < 7 * QuotientWitness.f233_t11.t := by
  decide +kernel

namespace Witness233t11

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t11
  let X := w.state 7
  let F := w.action [2,3,3] 7
  let cols := w.columnPair (b := 7) (by decide) f233_t11_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t11.inverse

end Witness233t11
end PrincipalNullity.FiniteChecks
