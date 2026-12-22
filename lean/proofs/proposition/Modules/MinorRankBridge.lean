import ContractionMatrix
import ModularMinor

open scoped BigOperators Matrix

namespace PrincipalNullity

theorem principalMinimum_le_of_modular_minor
    (dimensions : List ℕ) (state : Index dimensions → ℤ)
    {r : ℕ} (rows : Fin r → Row dimensions) (cols : Fin r → Index dimensions)
    (B : Matrix (Fin r) (Fin r) (ZMod 101))
    (h : B * ((contractionMatrix dimensions state).submatrix rows cols).map
      (fun x : ℤ => (x : ZMod 101)) = 1) :
    principalMinimum dimensions ≤ dimensions.prod - r := by
  have hdet := ModularMinor.complex_det_ne_zero_of_left_inverse _ B h
  let A := (contractionMatrix dimensions state).map (fun x : ℤ => (x : ℂ))
  have hminor : (A.submatrix rows cols).det ≠ 0 := hdet
  have hker : Module.finrank ℂ (LinearMap.ker A.mulVecLin) ≤ Fintype.card (Index dimensions) - r :=
    ModularMinor.kernel_finrank_le_of_rank_ge A (ModularMinor.rank_ge_of_minor A rows cols hminor)
  have hmin : principalMinimum dimensions ≤ principalNullity dimensions (fun x => (state x : ℂ)) :=
    csInf_le (OrderBot.bddBelow _) ⟨_, rfl⟩
  apply hmin.trans
  unfold principalNullity
  rw [contraction_eq_matrix_map, ← card_index]
  exact hker

end PrincipalNullity
