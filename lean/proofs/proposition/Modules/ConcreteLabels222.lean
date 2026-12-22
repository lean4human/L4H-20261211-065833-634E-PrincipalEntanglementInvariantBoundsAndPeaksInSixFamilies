import GenericQuotientLabels

open scoped BigOperators Matrix

namespace PrincipalNullity

private abbrev dims222 : List ℕ := [2,2,2]

private def dec222 (u : Fin 8) : Index dims222 :=
  fun i => ⟨u.val / 2 ^ (2 - i.val) % 2,
    (show ∀ j : Fin 3, 2 = dims222.get j from by decide +kernel) i ▸
      Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩

private def enc222 (x : Index dims222) : Fin 8 :=
  ⟨4 * (x 0).val + 2 * (x 1).val + (x 2).val, by
    have h0 := (x 0).isLt
    have h1 := (x 1).isLt
    have h2 := (x 2).isLt
    change (x 0).val < 2 at h0
    change (x 1).val < 2 at h1
    change (x 2).val < 2 at h2
    omega⟩

private theorem enc_dec222 : ∀ u, enc222 (dec222 u) = u := by
  decide +kernel

private def row222 (r : Fin 12) : Row dims222 :=
  let i : Fin 3 := ⟨r.val / 4, Nat.div_lt_of_lt_mul r.isLt⟩
  have hi : 2 = dims222.get i := (show ∀ j : Fin 3, 2 = dims222.get j from by decide +kernel) i
  ⟨i, (⟨r.val / 2 % 2, hi ▸ Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩,
    ⟨r.val % 2, hi ▸ Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩)⟩

def labels222 : QuotientLabels dims222 where
  rowCount := 12
  row := row222
  encode := enc222
  decode := dec222
  encode_decode := enc_dec222
  decode_row := by
    intro i
    revert i
    decide +kernel
  decode_digit := by
    decide +kernel
  encode_update := by
    decide +kernel

theorem labels222_checked :
    ∀ (u : Fin 8), labels222.encode (labels222.decode u) = u :=
  labels222.encode_decode

end PrincipalNullity
