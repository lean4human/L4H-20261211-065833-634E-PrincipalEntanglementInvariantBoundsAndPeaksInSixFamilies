import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t8_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t8.order,
      QuotientWitness.f2223_t8.row i < 21 := by
  decide +kernel

theorem f2223_t8_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t8.order,
      QuotientWitness.f2223_t8.col j < 16 * QuotientWitness.f2223_t8.t := by
  decide +kernel


abbrev minor8 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t8
  let X := w.state 16
  let F := w.action [2,2,2,3] 16
  let cols := w.columnPair (b := 16) (by decide) f2223_t8_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse8 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t8.inverse

end PrincipalNullity.FiniteChecks
