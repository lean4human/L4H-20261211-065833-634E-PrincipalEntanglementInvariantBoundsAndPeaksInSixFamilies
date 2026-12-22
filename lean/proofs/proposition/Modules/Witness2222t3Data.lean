import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t3_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t3.order,
      QuotientWitness.f2222_t3.row i < 16 := by
  decide +kernel

theorem f2222_t3_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t3.order,
      QuotientWitness.f2222_t3.col j < 13 * QuotientWitness.f2222_t3.t := by
  decide +kernel

namespace Witness2222t3

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t3
  let X := w.state 13
  let F := w.action [2,2,2,2] 13
  let cols := w.columnPair (b := 13) (by decide) f2222_t3_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t3.inverse

end Witness2222t3
end PrincipalNullity.FiniteChecks
