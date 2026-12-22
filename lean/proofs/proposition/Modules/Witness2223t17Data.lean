import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t17_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t17.order,
      QuotientWitness.f2223_t17.row i < 21 := by
  decide +kernel

theorem f2223_t17_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t17.order,
      QuotientWitness.f2223_t17.col j < 7 * QuotientWitness.f2223_t17.t := by
  decide +kernel


abbrev minor17 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t17
  let X := w.state 7
  let F := w.action [2,2,2,3] 7
  let cols := w.columnPair (b := 7) (by decide) f2223_t17_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse17 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t17.inverse

end PrincipalNullity.FiniteChecks
