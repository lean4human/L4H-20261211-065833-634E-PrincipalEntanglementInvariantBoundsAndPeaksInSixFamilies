import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t11_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t11.order,
      QuotientWitness.f2223_t11.row i < 21 := by
  decide +kernel

theorem f2223_t11_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t11.order,
      QuotientWitness.f2223_t11.col j < 13 * QuotientWitness.f2223_t11.t := by
  decide +kernel


abbrev minor11 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t11
  let X := w.state 13
  let F := w.action [2,2,2,3] 13
  let cols := w.columnPair (b := 13) (by decide) f2223_t11_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse11 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t11.inverse

end PrincipalNullity.FiniteChecks
