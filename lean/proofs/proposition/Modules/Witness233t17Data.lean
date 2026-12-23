import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t17_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t17.order,
      QuotientWitness.f233_t17.row i < 22 := by
  decide +kernel

theorem f233_t17_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t17.order,
      QuotientWitness.f233_t17.col j < 1 * QuotientWitness.f233_t17.t := by
  decide +kernel

namespace Witness233t17

abbrev minor : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f233_t17
  let X := w.state 1
  let F := w.action [2,3,3] 1
  let cols := w.columnPair (b := 1) (by decide) f233_t17_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f233_t17.inverse

end Witness233t17
end PrincipalNullity.FiniteChecks
