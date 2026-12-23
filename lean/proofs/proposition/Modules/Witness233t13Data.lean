import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t13_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t13.order,
      QuotientWitness.f233_t13.row i < 22 := by
  decide +kernel

theorem f233_t13_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t13.order,
      QuotientWitness.f233_t13.col j < 5 * QuotientWitness.f233_t13.t := by
  decide +kernel

namespace Witness233t13

abbrev minor : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  let w := QuotientWitness.f233_t13
  let X := w.state 5
  let F := w.action [2,3,3] 5
  let cols := w.columnPair (b := 5) (by decide) f233_t13_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  QuotientWitness.f233_t13.inverse

end Witness233t13
end PrincipalNullity.FiniteChecks
