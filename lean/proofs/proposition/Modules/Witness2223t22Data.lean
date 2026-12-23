import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t22_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t22.order,
      QuotientWitness.f2223_t22.row i < 21 := by
  decide +kernel

theorem f2223_t22_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t22.order,
      QuotientWitness.f2223_t22.col j < 2 * QuotientWitness.f2223_t22.t := by
  decide +kernel


abbrev minor22 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t22
  let X := w.state 2
  let F := w.action [2,2,2,3] 2
  let cols := w.columnPair (b := 2) (by decide) f2223_t22_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse22 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t22.inverse

end PrincipalNullity.FiniteChecks
