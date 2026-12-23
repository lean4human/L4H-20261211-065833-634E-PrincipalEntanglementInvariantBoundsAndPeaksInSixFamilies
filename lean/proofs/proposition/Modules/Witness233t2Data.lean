import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t2_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t2.order,
      QuotientWitness.f233_t2.row i < 22 := by
  decide +kernel

theorem f233_t2_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t2.order,
      QuotientWitness.f233_t2.col j < 16 * QuotientWitness.f233_t2.t := by
  decide +kernel

namespace Witness233t2

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t2
  let X := w.state 16
  let F := w.action [2,3,3] 16
  let cols := w.columnPair (b := 16) (by decide) f233_t2_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t2.inverse

end Witness233t2
end PrincipalNullity.FiniteChecks
