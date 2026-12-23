import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t10_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t10.order,
      QuotientWitness.f2223_t10.row i < 21 := by
  decide +kernel

theorem f2223_t10_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t10.order,
      QuotientWitness.f2223_t10.col j < 14 * QuotientWitness.f2223_t10.t := by
  decide +kernel


abbrev minor10 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t10
  let X := w.state 14
  let F := w.action [2,2,2,3] 14
  let cols := w.columnPair (b := 14) (by decide) f2223_t10_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse10 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t10.inverse

end PrincipalNullity.FiniteChecks
