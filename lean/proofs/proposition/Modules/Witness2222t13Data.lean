import QuotientInverseRows
import QuotientConsumer
import QuotientData2222

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2222_t13_rows_lt :
    ∀ i : Fin QuotientWitness.f2222_t13.order,
      QuotientWitness.f2222_t13.row i < 16 := by
  decide +kernel

theorem f2222_t13_cols_lt :
    ∀ j : Fin QuotientWitness.f2222_t13.order,
      QuotientWitness.f2222_t13.col j < 3 * QuotientWitness.f2222_t13.t := by
  decide +kernel

namespace Witness2222t13

abbrev minor : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  let w := QuotientWitness.f2222_t13
  let X := w.state 3
  let F := w.action [2,2,2,2] 3
  let cols := w.columnPair (b := 3) (by decide) f2222_t13_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse : Matrix (Fin 12) (Fin 12) (ZMod 101) :=
  QuotientWitness.f2222_t13.inverse

end Witness2222t13
end PrincipalNullity.FiniteChecks
