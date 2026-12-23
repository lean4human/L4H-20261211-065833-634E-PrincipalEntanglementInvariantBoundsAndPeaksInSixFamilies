import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t12_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t12.order,
      QuotientWitness.f2223_t12.row i < 21 := by
  decide +kernel

theorem f2223_t12_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t12.order,
      QuotientWitness.f2223_t12.col j < 12 * QuotientWitness.f2223_t12.t := by
  decide +kernel


abbrev minor12 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t12
  let X := w.state 12
  let F := w.action [2,2,2,3] 12
  let cols := w.columnPair (b := 12) (by decide) f2223_t12_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse12 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t12.inverse

end PrincipalNullity.FiniteChecks
