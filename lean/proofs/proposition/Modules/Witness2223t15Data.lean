import QuotientInverseRows
import QuotientConsumer
import QuotientData2223

open scoped Matrix

namespace PrincipalNullity.FiniteChecks

theorem f2223_t15_rows_lt :
    ∀ i : Fin QuotientWitness.f2223_t15.order,
      QuotientWitness.f2223_t15.row i < 21 := by
  decide +kernel

theorem f2223_t15_cols_lt :
    ∀ j : Fin QuotientWitness.f2223_t15.order,
      QuotientWitness.f2223_t15.col j < 9 * QuotientWitness.f2223_t15.t := by
  decide +kernel


abbrev minor15 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  let w := QuotientWitness.f2223_t15
  let X := w.state 9
  let F := w.action [2,2,2,3] 9
  let cols := w.columnPair (b := 9) (by decide) f2223_t15_cols_lt
  (QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))

abbrev inverse15 : Matrix (Fin 17) (Fin 17) (ZMod 101) :=
  QuotientWitness.f2223_t15.inverse

end PrincipalNullity.FiniteChecks
