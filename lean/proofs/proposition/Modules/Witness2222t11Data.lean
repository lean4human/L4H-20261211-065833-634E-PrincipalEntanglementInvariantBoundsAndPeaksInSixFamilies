import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t11_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t11.order,
      QuotientWitness.f2222_t11.row i < 16 := by
  decide +kernel

theorem f2222_t11_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t11.order,
      QuotientWitness.f2222_t11.col j < 5 * QuotientWitness.f2222_t11.t := by
  decide +kernel

namespace Witness2222t11

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t11
  let X := w.state 5
  let F := w.action [2,2,2,2] 5
  let cols := w.columnPair (b := 5) (by decide) f2222_t11_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t11.inverse

end Witness2222t11
end PrincipalNullity.FiniteChecks
