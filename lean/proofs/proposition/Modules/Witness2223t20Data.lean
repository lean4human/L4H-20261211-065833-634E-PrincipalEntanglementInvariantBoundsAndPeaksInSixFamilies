import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t20_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t20.order,
      QuotientWitness.f2223_t20.row i < 21 := by
  decide +kernel

theorem f2223_t20_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t20.order,
      QuotientWitness.f2223_t20.col j < 4 * QuotientWitness.f2223_t20.t := by
  decide +kernel


abbrev minor20 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t20
  let X := w.state 4
  let F := w.action [2,2,2,3] 4
  let cols := w.columnPair (b := 4) (by decide) f2223_t20_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse20 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t20.inverse

end PrincipalNullity.FiniteChecks
