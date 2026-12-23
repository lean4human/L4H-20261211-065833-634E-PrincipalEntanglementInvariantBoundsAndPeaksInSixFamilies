import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t14_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t14.order,
      QuotientWitness.f233_t14.row i < 22 := by
  decide +kernel

theorem f233_t14_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t14.order,
      QuotientWitness.f233_t14.col j < 4 * QuotientWitness.f233_t14.t := by
  decide +kernel

namespace Witness233t14

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t14
  let X := w.state 4
  let F := w.action [2,3,3] 4
  let cols := w.columnPair (b := 4) (by decide) f233_t14_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t14.inverse

end Witness233t14
end PrincipalNullity.FiniteChecks
