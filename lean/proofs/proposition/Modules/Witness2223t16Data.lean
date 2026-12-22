import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t16_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t16.order,
      QuotientWitness.f2223_t16.row i < 21 := by
  decide +kernel

theorem f2223_t16_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t16.order,
      QuotientWitness.f2223_t16.col j < 8 * QuotientWitness.f2223_t16.t := by
  decide +kernel


abbrev minor16 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t16
  let X := w.state 8
  let F := w.action [2,2,2,3] 8
  let cols := w.columnPair (b := 8) (by decide) f2223_t16_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse16 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t16.inverse

end PrincipalNullity.FiniteChecks
