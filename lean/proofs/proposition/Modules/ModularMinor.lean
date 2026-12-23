import Mathlib

theorem ModularMinor.rank_ge_of_minor
    {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n]
    {r : ℕ} (A : Matrix m n F)
    (rows : Fin r → m) (cols : Fin r → n)
    (hdet : (A.submatrix rows cols).det ≠ 0) :
    r ≤ A.rank := by
  calc
    r = (A.submatrix rows cols).rank := by
      simpa using (Matrix.rank_of_det_ne_zero hdet).symm
    _ ≤ A.rank := Matrix.rank_submatrix_le A rows cols

theorem ModularMinor.kernel_finrank_le_of_rank_ge
    {F : Type} [Field F] {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n F) {r : ℕ} (hr : r ≤ A.rank) :
    Module.finrank F (LinearMap.ker A.mulVecLin) ≤ Fintype.card n - r := by
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change A.rank + Module.finrank F (LinearMap.ker A.mulVecLin) =
      Fintype.card n at hdim
  omega

theorem ModularMinor.int_det_ne_zero_of_mod
    {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℤ)
    (hmod : (M.map (fun x : ℤ => (x : ZMod 101))).det ≠ 0) :
    M.det ≠ 0 := by
  intro hzero
  apply hmod
  rw [← Int.cast_det, hzero, Int.cast_zero]

theorem ModularMinor.complex_det_ne_zero_of_mod
    {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℤ)
    (hmod : (M.map (fun x : ℤ => (x : ZMod 101))).det ≠ 0) :
    (M.map (fun x : ℤ => (x : ℂ))).det ≠ 0 := by
  rw [← Int.cast_det]
  exact fun h => ModularMinor.int_det_ne_zero_of_mod M hmod (Int.cast_eq_zero.mp h)

/-- The inverse computed by modular elimination is checked entrywise. -/
theorem ModularMinor.complex_det_ne_zero_of_left_inverse
    {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℤ) (B : Matrix m m (ZMod 101))
    (h : B * M.map (fun x : ℤ => (x : ZMod 101)) = 1) :
    (M.map (fun x : ℤ => (x : ℂ))).det ≠ 0 :=
  letI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  ModularMinor.complex_det_ne_zero_of_mod M (Matrix.det_ne_zero_of_left_inverse h)
