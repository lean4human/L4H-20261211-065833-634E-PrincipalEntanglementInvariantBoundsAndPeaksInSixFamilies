import ModularMinor
import Mathlib.LinearAlgebra.Matrix.SchurComplement

structure QuotientWitness where
  t : ℕ
  seed : ℕ
  order : ℕ
  rowIndices : Array ℕ
  colIndices : Array ℕ
  inverseEntries : Array ℕ

def QuotientWitness.row (w : QuotientWitness) (i : Fin w.order) : ℕ :=
  (w.rowIndices[i.val]?).getD 0

def QuotientWitness.col (w : QuotientWitness) (j : Fin w.order) : ℕ :=
  (w.colIndices[j.val]?).getD 0

def QuotientWitness.inverse (w : QuotientWitness) :
    Matrix (Fin w.order) (Fin w.order) (ZMod 101) :=
  fun i j => ((w.inverseEntries[i.val * w.order + j.val]?).getD 0 : ℕ)

def QuotientWitness.tail (seed length : ℕ) : Array ℕ :=
  ((List.range length).foldl (fun (acc : ℕ × Array ℕ) _ =>
    let next := (16807 * acc.1) % 2147483647
    (next, acc.2.push (next % 101))) (seed, Array.empty)).2

def QuotientWitness.state (w : QuotientWitness) (b : ℕ) :
    Matrix (Fin (w.t + b)) (Fin w.t) ℤ :=
  let tail := QuotientWitness.tail w.seed (b * w.t)
  fun u k =>
    if u.val < w.t then
      if u.val = k.val then 1 else 0
    else
      ((tail[(u.val - w.t) * w.t + k.val]?).getD 0 : ℕ)

def QuotientWitness.decodeRow (dims : List ℕ) (row : ℕ) : ℕ × ℕ × ℕ :=
  match dims with
  | [] => (0, 0, 0)
  | d :: ds =>
    if row < d * d then (0, row / d, row % d)
    else
      let (i, a, b) := QuotientWitness.decodeRow ds (row - d*d)
      (i + 1, a, b)

def QuotientWitness.action (w : QuotientWitness) (dims : List ℕ) (b : ℕ) :
    Fin w.order → Fin (w.t + b) → Fin w.t → ℤ :=
  let X := w.state b
  fun i u k =>
    let (site, source, target) := QuotientWitness.decodeRow dims (w.row i)
    let stride := (dims.drop (site + 1)).prod
    let sourceRow := u.val - target * stride + source * stride
    if u.val / stride % dims.getD site 0 = target then
      if h : sourceRow < w.t + b then X ⟨sourceRow, h⟩ k else 0
    else 0

def QuotientWitness.columnPair (w : QuotientWitness) {b : ℕ}
    (ht : 0 < w.t) (hc : ∀ j : Fin w.order, w.col j < b * w.t)
    (j : Fin w.order) : Fin b × Fin w.t :=
  (⟨w.col j / w.t, Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hc j)⟩,
   ⟨w.col j % w.t, Nat.mod_lt _ ht⟩)

def QuotientModel.upperRight {t b r : ℕ} (X : Matrix (Fin (t+b)) (Fin t) ℤ)
    (cols : Fin r → Fin b × Fin t) :
    Matrix (Fin t × Fin t) (Fin r) ℤ :=
  fun a j => if (cols j).2 = a.2 then X (Fin.natAdd t (cols j).1) a.1 else 0

def QuotientModel.lowerLeft {t b r : ℕ} (F : Fin r → Fin (t+b) → Fin t → ℤ) :
    Matrix (Fin r) (Fin t × Fin t) ℤ :=
  fun i a => F i (Fin.castAdd b a.1) a.2

def QuotientModel.lowerRight {t b r : ℕ} (F : Fin r → Fin (t+b) → Fin t → ℤ)
    (cols : Fin r → Fin b × Fin t) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j => F i (Fin.natAdd t (cols j).1) (cols j).2

def QuotientModel.minor {t b r : ℕ} (X : Matrix (Fin (t+b)) (Fin t) ℤ)
    (F : Fin r → Fin (t+b) → Fin t → ℤ)
    (cols : Fin r → Fin b × Fin t) : Matrix (Fin r) (Fin r) ℤ :=
  fun i j =>
    F i (Fin.natAdd t (cols j).1) (cols j).2 -
      (List.ofFn fun a : Fin t =>
        F i (Fin.castAdd b a) (cols j).2 * X (Fin.natAdd t (cols j).1) a).sum

theorem QuotientModel.minor_eq_schur {t b r : ℕ}
    (X : Matrix (Fin (t+b)) (Fin t) ℤ) (F : Fin r → Fin (t+b) → Fin t → ℤ)
    (cols : Fin r → Fin b × Fin t) :
    QuotientModel.minor X F cols =
      QuotientModel.lowerRight F cols -
        QuotientModel.lowerLeft F * QuotientModel.upperRight X cols := by
  ext i j
  have hproduct :
      (QuotientModel.lowerLeft F * QuotientModel.upperRight X cols) i j =
        ∑ a : Fin t, F i (Fin.castAdd b a) (cols j).2 * X (Fin.natAdd t (cols j).1) a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [QuotientModel.lowerLeft, QuotientModel.upperRight, mul_ite]
  simp only [QuotientModel.minor, QuotientModel.lowerRight, Matrix.sub_apply,
    Fin.sum_ofFn, hproduct]

def QuotientModel.checkInverse {r : ℕ} (B A : Matrix (Fin r) (Fin r) (ZMod 101)) : Bool :=
  (List.ofFn fun i : Fin r =>
    (List.ofFn fun j : Fin r =>
      decide ((List.ofFn fun k : Fin r => B i k * A k j).sum =
        if i = j then (1 : ZMod 101) else 0)).all id).all id

theorem QuotientModel.checkInverse_sound {r : ℕ} (B A : Matrix (Fin r) (Fin r) (ZMod 101))
    (h : QuotientModel.checkInverse B A = true) :
    B * A = 1 := by
  ext i j
  unfold QuotientModel.checkInverse at h
  have hi := List.all_eq_true.mp h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hj := List.all_eq_true.mp hi _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hentry := of_decide_eq_true hj
  simpa [Fin.sum_ofFn, Matrix.mul_apply, Matrix.one_apply] using hentry

theorem QuotientModel.rank_ge_of_integer_block
    {m n : Type} [Fintype m] [Fintype n] {t b r : ℕ}
    (A : Matrix m n ℂ)
    (rows : ((Fin t × Fin t) ⊕ Fin r) → m)
    (cols : ((Fin t × Fin t) ⊕ Fin r) → n)
    (X : Matrix (Fin (t+b)) (Fin t) ℤ) (F : Fin r → Fin (t+b) → Fin t → ℤ)
    (extra : Fin r → Fin b × Fin t)
    (B : Matrix (Fin r) (Fin r) (ZMod 101))
    (hblock : A.submatrix rows cols =
      (Matrix.fromBlocks (1 : Matrix (Fin t × Fin t) (Fin t × Fin t) ℤ)
        (QuotientModel.upperRight X extra) (QuotientModel.lowerLeft F)
        (QuotientModel.lowerRight F extra)).map (fun z : ℤ => (z : ℂ)))
    (hinv : QuotientModel.checkInverse B
      ((QuotientModel.minor X F extra).map (fun z : ℤ => (z : ZMod 101))) = true) :
    t*t + r ≤ A.rank := by
  let : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  have hmod := Matrix.det_ne_zero_of_left_inverse (QuotientModel.checkInverse_sound _ _ hinv)
  have hminor := ModularMinor.int_det_ne_zero_of_mod _ hmod
  rw [QuotientModel.minor_eq_schur] at hminor
  have hdet : (A.submatrix rows cols).det ≠ 0 := by
    rw [hblock, ← Int.cast_det, Matrix.det_fromBlocks_one₁₁]
    exact fun hz => hminor (Int.cast_eq_zero.mp hz)
  have hr := Matrix.rank_of_det_ne_zero hdet
  have h := Matrix.rank_submatrix_le A rows cols
  rw [hr, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact h

