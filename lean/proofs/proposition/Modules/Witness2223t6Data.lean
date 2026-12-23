import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t6_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t6.order,
      QuotientWitness.f2223_t6.row i < 21 := by
  decide +kernel

theorem f2223_t6_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t6.order,
      QuotientWitness.f2223_t6.col j < 18 * QuotientWitness.f2223_t6.t := by
  decide +kernel


abbrev minor6 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t6
  let X := w.state 18
  let F := w.action [2,2,2,3] 18
  let cols := w.columnPair (b := 18) (by decide) f2223_t6_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse6 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t6.inverse

end PrincipalNullity.FiniteChecks
