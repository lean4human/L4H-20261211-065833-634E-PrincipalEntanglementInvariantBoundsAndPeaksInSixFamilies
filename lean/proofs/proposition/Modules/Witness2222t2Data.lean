import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t2_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t2.order,
      QuotientWitness.f2222_t2.row i < 16 := by
  decide +kernel

theorem f2222_t2_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t2.order,
      QuotientWitness.f2222_t2.col j < 14 * QuotientWitness.f2222_t2.t := by
  decide +kernel

namespace Witness2222t2

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t2
  let X := w.state 14
  let F := w.action [2,2,2,2] 14
  let cols := w.columnPair (b := 14) (by decide) f2222_t2_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t2.inverse

end Witness2222t2
end PrincipalNullity.FiniteChecks
