import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t14_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t14.order,
      QuotientWitness.f2223_t14.row i < 21 := by
  decide +kernel

theorem f2223_t14_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t14.order,
      QuotientWitness.f2223_t14.col j < 10 * QuotientWitness.f2223_t14.t := by
  decide +kernel


abbrev minor14 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t14
  let X := w.state 10
  let F := w.action [2,2,2,3] 10
  let cols := w.columnPair (b := 10) (by decide) f2223_t14_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse14 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t14.inverse

end PrincipalNullity.FiniteChecks
