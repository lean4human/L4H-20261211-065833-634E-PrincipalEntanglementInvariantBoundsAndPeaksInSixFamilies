import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t6_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t6.order,
      QuotientWitness.f233_t6.row i < 22 := by
  decide +kernel

theorem f233_t6_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t6.order,
      QuotientWitness.f233_t6.col j < 12 * QuotientWitness.f233_t6.t := by
  decide +kernel

namespace Witness233t6

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t6
  let X := w.state 12
  let F := w.action [2,3,3] 12
  let cols := w.columnPair (b := 12) (by decide) f233_t6_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t6.inverse

end Witness233t6
end PrincipalNullity.FiniteChecks
