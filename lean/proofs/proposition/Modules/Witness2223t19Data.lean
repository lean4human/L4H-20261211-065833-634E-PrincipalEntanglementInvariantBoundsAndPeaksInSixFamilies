import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t19_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t19.order,
      QuotientWitness.f2223_t19.row i < 21 := by
  decide +kernel

theorem f2223_t19_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t19.order,
      QuotientWitness.f2223_t19.col j < 5 * QuotientWitness.f2223_t19.t := by
  decide +kernel


abbrev minor19 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t19
  let X := w.state 5
  let F := w.action [2,2,2,3] 5
  let cols := w.columnPair (b := 5) (by decide) f2223_t19_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse19 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t19.inverse

end PrincipalNullity.FiniteChecks
