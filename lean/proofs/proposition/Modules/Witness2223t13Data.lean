import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t13_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t13.order,
      QuotientWitness.f2223_t13.row i < 21 := by
  decide +kernel

theorem f2223_t13_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t13.order,
      QuotientWitness.f2223_t13.col j < 11 * QuotientWitness.f2223_t13.t := by
  decide +kernel


abbrev minor13 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t13
  let X := w.state 11
  let F := w.action [2,2,2,3] 11
  let cols := w.columnPair (b := 11) (by decide) f2223_t13_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse13 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t13.inverse

end PrincipalNullity.FiniteChecks
