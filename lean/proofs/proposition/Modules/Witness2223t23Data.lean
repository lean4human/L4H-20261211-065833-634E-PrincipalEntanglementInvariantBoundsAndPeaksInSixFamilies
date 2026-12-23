import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t23_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t23.order,
      QuotientWitness.f2223_t23.row i < 21 := by
  decide +kernel

theorem f2223_t23_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t23.order,
      QuotientWitness.f2223_t23.col j < 1 * QuotientWitness.f2223_t23.t := by
  decide +kernel


abbrev minor23 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t23
  let X := w.state 1
  let F := w.action [2,2,2,3] 1
  let cols := w.columnPair (b := 1) (by decide) f2223_t23_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse23 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t23.inverse

end PrincipalNullity.FiniteChecks
