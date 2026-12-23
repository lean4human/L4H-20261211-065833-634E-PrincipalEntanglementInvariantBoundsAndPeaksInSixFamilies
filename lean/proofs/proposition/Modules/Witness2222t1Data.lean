import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t1_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t1.order,
      QuotientWitness.f2222_t1.row i < 16 := by
  decide +kernel

theorem f2222_t1_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t1.order,
      QuotientWitness.f2222_t1.col j < 15 * QuotientWitness.f2222_t1.t := by
  decide +kernel

namespace Witness2222t1

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t1
  let X := w.state 15
  let F := w.action [2,2,2,2] 15
  let cols := w.columnPair (b := 15) (by decide) f2222_t1_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t1.inverse

end Witness2222t1
end PrincipalNullity.FiniteChecks
