import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t6_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t6.order,
      QuotientWitness.f2222_t6.row i < 16 := by
  decide +kernel

theorem f2222_t6_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t6.order,
      QuotientWitness.f2222_t6.col j < 10 * QuotientWitness.f2222_t6.t := by
  decide +kernel

namespace Witness2222t6

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t6
  let X := w.state 10
  let F := w.action [2,2,2,2] 10
  let cols := w.columnPair (b := 10) (by decide) f2222_t6_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t6.inverse

end Witness2222t6
end PrincipalNullity.FiniteChecks
