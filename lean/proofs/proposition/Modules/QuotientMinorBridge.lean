import QuotientRank
import MinorRankBridge

open scoped BigOperators Matrix

namespace PrincipalNullity

/-- A small quotient left inverse certifies the rank of a full selected block.
The hypotheses are entrywise and can be supplied by mixed-radix labels. -/
theorem principalMinimum_le_of_quotient_minor
    (dimensions : List ℕ) (state : Index dimensions → ℤ)
    {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [Fintype c]
    (fullRows : a ⊕ b → Row dimensions) (fullCols : a ⊕ c → Index dimensions)
    (U : Matrix a c ℤ) (V : Matrix b a ℤ) (W : Matrix b c ℤ)
    (hblock : (contractionMatrix dimensions state).submatrix fullRows fullCols =
      Matrix.fromBlocks 1 U V W)
    {r : ℕ} (rows : Fin r → b) (cols : Fin r → c)
    (B : Matrix (Fin r) (Fin r) (ZMod 101))
    (hminor : B * ((W - V * U).submatrix rows cols).map
      (fun x : ℤ => (x : ZMod 101)) = 1) :
    principalMinimum dimensions ≤ dimensions.prod - (Fintype.card a + r) := by
  let cast : ℤ →+* ℂ := Int.castRingHom ℂ
  let A := (contractionMatrix dimensions state).map cast
  let u := U.map cast
  let v := V.map cast
  let w := W.map cast
  have h := ModularMinor.complex_det_ne_zero_of_left_inverse _ B hminor
  have hQ : ((w - v * u).submatrix rows cols).det ≠ 0 := by
    change ((W.map cast - V.map cast * U.map cast).submatrix rows cols).det ≠ 0
    rw [← Matrix.map_mul, ← Matrix.map_sub _ (map_sub cast) _ _]
    exact h
  have hr := rank_lower_of_identity_block_minor u v w rows cols hQ
  have hblock' : A.submatrix fullRows fullCols = Matrix.fromBlocks 1 u v w := by
    change ((contractionMatrix dimensions state).submatrix fullRows fullCols).map cast = _
    rw [hblock, Matrix.fromBlocks_map, Matrix.map_one _ (map_zero cast) (map_one cast)]
  have hArank : Fintype.card a + r ≤ A.rank :=
    (hr.trans_eq (congrArg Matrix.rank hblock').symm).trans (Matrix.rank_submatrix_le A _ _)
  have hn := ModularMinor.kernel_finrank_le_of_rank_ge A hArank
  have hmin : principalMinimum dimensions ≤ principalNullity dimensions (fun x => (state x : ℂ)) :=
    csInf_le (OrderBot.bddBelow _) ⟨_, rfl⟩
  apply hmin.trans
  unfold principalNullity
  rw [contraction_eq_matrix_map, ← card_index]
  exact hn

end PrincipalNullity
