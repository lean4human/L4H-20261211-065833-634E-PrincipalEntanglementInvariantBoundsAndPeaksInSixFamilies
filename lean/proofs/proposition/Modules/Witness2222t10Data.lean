import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t10_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t10.order,
      QuotientWitness.f2222_t10.row i < 16 := by
  decide +kernel

theorem f2222_t10_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t10.order,
      QuotientWitness.f2222_t10.col j < 6 * QuotientWitness.f2222_t10.t := by
  decide +kernel

namespace Witness2222t10

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t10
  let X := w.state 6
  let F := w.action [2,2,2,2] 6
  let cols := w.columnPair (b := 6) (by decide) f2222_t10_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t10.inverse

end Witness2222t10
end PrincipalNullity.FiniteChecks
