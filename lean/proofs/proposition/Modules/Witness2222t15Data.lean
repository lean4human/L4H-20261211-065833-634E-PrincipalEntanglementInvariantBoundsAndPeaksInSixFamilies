import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t15_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t15.order,
      QuotientWitness.f2222_t15.row i < 16 := by
  decide +kernel

theorem f2222_t15_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t15.order,
      QuotientWitness.f2222_t15.col j < 1 * QuotientWitness.f2222_t15.t := by
  decide +kernel

namespace Witness2222t15

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t15
  let X := w.state 1
  let F := w.action [2,2,2,2] 1
  let cols := w.columnPair (b := 1) (by decide) f2222_t15_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t15.inverse

end Witness2222t15
end PrincipalNullity.FiniteChecks
