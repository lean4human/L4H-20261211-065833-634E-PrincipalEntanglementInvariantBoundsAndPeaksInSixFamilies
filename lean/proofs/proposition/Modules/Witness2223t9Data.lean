import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t9_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t9.order,
      QuotientWitness.f2223_t9.row i < 21 := by
  decide +kernel

theorem f2223_t9_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t9.order,
      QuotientWitness.f2223_t9.col j < 15 * QuotientWitness.f2223_t9.t := by
  decide +kernel


abbrev minor9 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t9
  let X := w.state 15
  let F := w.action [2,2,2,3] 15
  let cols := w.columnPair (b := 15) (by decide) f2223_t9_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse9 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t9.inverse

end PrincipalNullity.FiniteChecks
