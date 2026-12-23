import QuotientInverseRows
import QuotientConsumer
import QuotientData224

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f224_t15_rows_lt :
    ∀ i : Fin QuotientWitness.f224_t15.order,
      QuotientWitness.f224_t15.row i < 24 := by
  decide +kernel

theorem f224_t15_cols_lt :
    ∀ j : Fin QuotientWitness.f224_t15.order,
      QuotientWitness.f224_t15.col j < 1 * QuotientWitness.f224_t15.t := by
  decide +kernel

namespace Witness224t15

abbrev minor : Matrix (Fin 15) (Fin 15) (ZMod 101) :=
  let w := QuotientWitness.f224_t15
  let X := w.state 1
  let F := w.action [2,2,4] 1
  let cols := w.columnPair (b := 1) (by decide) f224_t15_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 15) (Fin 15) (ZMod 101) :=
  QuotientWitness.f224_t15.inverse

end Witness224t15
end PrincipalNullity.FiniteChecks
