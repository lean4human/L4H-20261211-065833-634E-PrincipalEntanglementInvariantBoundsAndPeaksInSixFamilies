import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t18_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t18.order,
      QuotientWitness.f2223_t18.row i < 21 := by
  decide +kernel

theorem f2223_t18_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t18.order,
      QuotientWitness.f2223_t18.col j < 6 * QuotientWitness.f2223_t18.t := by
  decide +kernel


abbrev minor18 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t18
  let X := w.state 6
  let F := w.action [2,2,2,3] 6
  let cols := w.columnPair (b := 6) (by decide) f2223_t18_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse18 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t18.inverse

end PrincipalNullity.FiniteChecks
