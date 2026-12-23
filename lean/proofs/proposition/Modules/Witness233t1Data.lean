import QuotientInverseRows
import QuotientConsumer
import QuotientData233

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f233_t1_rows_lt :
    ∀ i : Fin QuotientWitness.f233_t1.order,
      QuotientWitness.f233_t1.row i < 22 := by
  decide +kernel

theorem f233_t1_cols_lt :
    ∀ j : Fin QuotientWitness.f233_t1.order,
      QuotientWitness.f233_t1.col j < 17 * QuotientWitness.f233_t1.t := by
  decide +kernel

namespace Witness233t1

abbrev minor : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f233_t1
  let X := w.state 17
  let F := w.action [2,3,3] 17
  let cols := w.columnPair (b := 17) (by decide) f233_t1_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f233_t1.inverse

end Witness233t1
end PrincipalNullity.FiniteChecks
