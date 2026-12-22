import LabelledQuotientBlock
import QuotientConsumer

open scoped BigOperators Matrix

namespace PrincipalNullity

private abbrev prefix222 : List ℕ := [2, 2, 2]

private def decode222 (u : Fin 8) : Index prefix222 :=
  fun i => ⟨u.val / (2 ^ (2 - i.val)) % 2, (show ∀ j : Fin 3, 2 = prefix222.get j from by decide +kernel) i ▸ Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩

private def encode222 (x : Index prefix222) : Fin 8 :=
  ⟨4 * (x 0).val + 2 * (x 1).val + (x 2).val, by
    have h₀ := (x 0).isLt
    have h₁ := (x 1).isLt
    have h₂ := (x 2).isLt
    change (x 0).val < 2 at h₀
    change (x 1).val < 2 at h₁
    change (x 2).val < 2 at h₂
    omega⟩

private theorem encode_decode222 : ∀ u, encode222 (decode222 u) = u := by
  decide +kernel

private def prefixRow222 (r : Fin 12) : Row prefix222 :=
  let i : Fin 3 := ⟨r.val / 4, Nat.div_lt_of_lt_mul r.isLt⟩
  have hi : 2 = prefix222.get i := (show ∀ j : Fin 3, 2 = prefix222.get j from by decide +kernel) i
  ⟨i, (⟨r.val / 2 % 2, hi ▸ Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩,
    ⟨r.val % 2, hi ▸ Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩)⟩

private abbrev seed20 : QuotientWitness := QuotientWitness.f222_t1

private def seed20Rows (i : Fin seed20.order) : Row prefix222 :=
  prefixRow222 ⟨seed20.row i, (show ∀ j : Fin seed20.order, seed20.row j < 12 from by decide +kernel) i⟩

private def seed20Columns : Fin seed20.order → Fin 7 × Fin 1 :=
  seed20.columnPair (by decide) (by decide +kernel)

private theorem seed20_decode_row (i : Fin seed20.order) :
    QuotientWitness.decodeRow prefix222 (seed20.row i) =
      ((seed20Rows i).1.val, (seed20Rows i).2.1.val, (seed20Rows i).2.2.val) := by
  revert i
  decide +kernel

private theorem seed20_decode_digit :
    ∀ (i : Fin seed20.order) (u : Fin 8),
      u.val / (prefix222.drop ((seed20Rows i).1.val + 1)).prod %
          prefix222.getD (seed20Rows i).1.val 0 =
        (decode222 u (seed20Rows i).1).val := by
  decide +kernel

private theorem seed20_encode_update :
    ∀ (i : Fin seed20.order) (u : Fin 8),
      decode222 u (seed20Rows i).1 = (seed20Rows i).2.2 →
      let stride := (prefix222.drop ((seed20Rows i).1.val + 1)).prod
      (encode222 (Function.update (decode222 u) (seed20Rows i).1 (seed20Rows i).2.1)).val =
        u.val - (seed20Rows i).2.2.val * stride + (seed20Rows i).2.1.val * stride := by
  decide +kernel

private theorem seed20_action_eq (i : Fin seed20.order) (u : Fin 8) (k : Fin 1) :
    seed20.action prefix222 7 i u k =
      if decode222 u (seed20Rows i).1 = (seed20Rows i).2.2 then
        seed20.state 7 (encode222 (Function.update (decode222 u) (seed20Rows i).1
          (seed20Rows i).2.1)) k else 0 := by
  unfold QuotientWitness.action
  rw [seed20_decode_row]
  dsimp only
  rw [seed20_decode_digit]
  by_cases h : decode222 u (seed20Rows i).1 = (seed20Rows i).2.2
  · have hv := congrArg Fin.val h
    rw [ite_eq_left hv, ite_eq_left h, ← seed20_encode_update i u h]
    have ht : seed20.t = 1 := rfl
    change (if h : (encode222 (Function.update (decode222 u) (seed20Rows i).1
        (seed20Rows i).2.1)).val < seed20.t + 7 then
      seed20.state 7 ⟨_, h⟩ k else 0) = _
    have hh : (encode222 (Function.update (decode222 u) (seed20Rows i).1
        (seed20Rows i).2.1)).val < seed20.t + 7 := by rw [ht]; exact (encode222 _).isLt
    rw [dite_eq_left hh]
    rfl
  · have hv : (decode222 u (seed20Rows i).1).val ≠ (seed20Rows i).2.2.val :=
      fun hh => h (Fin.ext hh)
    rw [ite_eq_right hv, ite_eq_right h]

private theorem seed20_block :
    (contractionMatrix (prefix222 ++ [1]) (labelledState prefix222 (seed20.state 7) encode222)).submatrix
      (labelledRows prefix222 1 seed20.order seed20Rows)
      (labelledColumns prefix222 decode222 seed20Columns) =
      Matrix.fromBlocks 1 (QuotientModel.upperRight (seed20.state 7) seed20Columns)
        (QuotientModel.lowerLeft (seed20.action prefix222 7))
        (QuotientModel.lowerRight (seed20.action prefix222 7) seed20Columns) := by
  exact labelled_quotient_block prefix222 (seed20.state 7) encode222 decode222 encode_decode222
    seed20Rows seed20Columns (seed20.action prefix222 7)
    (by decide +kernel)
    seed20_action_eq

theorem seed20_principalMinimum_eq_zero : principalMinimum [2,2,2,1] = 0 := by
  have h := QuotientModel.principalMinimum_le_of_checked_block
    (prefix222 ++ [1]) (labelledState prefix222 (seed20.state 7) encode222)
    _ _ (seed20.state 7) (seed20.action prefix222 7) seed20Columns seed20.inverse
    seed20_block QuotientWitness.seed20_inverse
  exact Nat.eq_zero_of_le_zero h

end PrincipalNullity
