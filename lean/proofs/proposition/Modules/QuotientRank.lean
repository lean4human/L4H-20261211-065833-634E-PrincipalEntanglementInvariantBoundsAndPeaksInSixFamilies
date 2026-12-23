import Mathlib.LinearAlgebra.Matrix.SchurComplement
import ModularMinor

open scoped BigOperators Matrix

namespace PrincipalNullity

/-- Restrict the Schur complement to a square minor while keeping the
identity block intact. -/
theorem rank_lower_of_identity_block_minor {F : Type} [Field F]
    {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [Fintype c]
    {r : ℕ} (U : Matrix a c F) (V : Matrix b a F) (W : Matrix b c F)
    (rows : Fin r → b) (cols : Fin r → c)
    (hdet : ((W - V * U).submatrix rows cols).det ≠ 0) :
    Fintype.card a + r ≤ (Matrix.fromBlocks 1 U V W).rank := by
  classical
  let eRows : (a ⊕ Fin r) → a ⊕ b := Sum.map id rows
  let eCols : (a ⊕ Fin r) → a ⊕ c := Sum.map id cols
  let H := (Matrix.fromBlocks (1 : Matrix a a F) U V W).submatrix eRows eCols
  have hH : H = Matrix.fromBlocks (1 : Matrix a a F)
      (U.submatrix id cols) (V.submatrix rows id) (W.submatrix rows cols) := by
    ext i j
    cases i <;> cases j <;> rfl
  have hQ : (W.submatrix rows cols - (V.submatrix rows id) * (U.submatrix id cols)) =
      (W - V * U).submatrix rows cols := by
    ext i j
    simp [Matrix.mul_apply, Matrix.submatrix_apply]
  have hdetH : H.det ≠ 0 := by
    rw [hH, Matrix.det_fromBlocks_one₁₁, hQ]
    exact hdet
  have hr : H.rank = Fintype.card a + r := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdetH
  rw [← hr]
  exact Matrix.rank_submatrix_le _ eRows eCols

end PrincipalNullity
