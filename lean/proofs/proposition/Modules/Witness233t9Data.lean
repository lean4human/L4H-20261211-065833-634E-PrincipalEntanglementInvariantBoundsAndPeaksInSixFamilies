import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t9_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t9.order,
      QuotientWitness.f233_t9.row i < 22 := by
  decide +kernel

theorem f233_t9_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t9.order,
      QuotientWitness.f233_t9.col j < 9 * QuotientWitness.f233_t9.t := by
  decide +kernel

namespace Witness233t9

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t9
  let X := w.state 9
  let F := w.action [2,3,3] 9
  let cols := w.columnPair (b := 9) (by decide) f233_t9_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t9.inverse

end Witness233t9
end PrincipalNullity.FiniteChecks
