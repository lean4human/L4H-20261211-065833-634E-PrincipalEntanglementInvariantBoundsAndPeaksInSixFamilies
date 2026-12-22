import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t7_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t7.order,
      QuotientWitness.f233_t7.row i < 22 := by
  decide +kernel

theorem f233_t7_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t7.order,
      QuotientWitness.f233_t7.col j < 11 * QuotientWitness.f233_t7.t := by
  decide +kernel

namespace Witness233t7

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t7
  let X := w.state 11
  let F := w.action [2,3,3] 11
  let cols := w.columnPair (b := 11) (by decide) f233_t7_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t7.inverse

end Witness233t7
end PrincipalNullity.FiniteChecks
