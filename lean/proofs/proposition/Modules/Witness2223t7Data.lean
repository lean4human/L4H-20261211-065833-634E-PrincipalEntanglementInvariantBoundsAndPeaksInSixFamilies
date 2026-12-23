import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t7_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t7.order,
      QuotientWitness.f2223_t7.row i < 21 := by
  decide +kernel

theorem f2223_t7_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t7.order,
      QuotientWitness.f2223_t7.col j < 17 * QuotientWitness.f2223_t7.t := by
  decide +kernel


abbrev minor7 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t7
  let X := w.state 17
  let F := w.action [2,2,2,3] 17
  let cols := w.columnPair (b := 17) (by decide) f2223_t7_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse7 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t7.inverse

end PrincipalNullity.FiniteChecks
