import GenericQuotientLabels

open scoped BigOperators Matrix

namespace PrincipalNullity

private abbrev dims2222 : List ℕ := [2,2,2,2]

private def dec2222 (u : Fin 16) : Index dims2222 :=
  fun i => ⟨u.val / 2 ^ (3 - i.val) % 2,
    (show ∀ j : Fin 4, 2 = dims2222.get j from by decide +kernel) i ▸
      Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩

private def enc2222 (x : Index dims2222) : Fin 16 :=
  ⟨8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val, by
    have h0 := (x 0).isLt
    have h1 := (x 1).isLt
    have h2 := (x 2).isLt
    have h3 := (x 3).isLt
    change (x 0).val < 2 at h0
    change (x 1).val < 2 at h1
    change (x 2).val < 2 at h2
    change (x 3).val < 2 at h3
    omega⟩

private theorem enc_dec2222 : ∀ u, enc2222 (dec2222 u) = u := by
  decide +kernel

private def row2222 (r : Fin 16) : Row dims2222 :=
  let i : Fin 4 := ⟨r.val / 4, Nat.div_lt_of_lt_mul r.isLt⟩
  have hi : 2 = dims2222.get i := (show ∀ j : Fin 4, 2 = dims2222.get j from by decide +kernel) i
  ⟨i, (⟨r.val / 2 % 2, hi ▸ Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩,
    ⟨r.val % 2, hi ▸ Nat.mod_lt _ (by decide : 0 < (2 : ℕ))⟩)⟩

def labels2222 : QuotientLabels dims2222 where
  rowCount := 16
  row := row2222
  encode := enc2222
  decode := dec2222
  encode_decode := enc_dec2222
  decode_row := by
    intro i
    revert i
    decide +kernel
  decode_digit := by
    decide +kernel
  encode_update := by
    decide +kernel

theorem labels2222_checked :
    ∀ (u : Fin 16), labels2222.encode (labels2222.decode u) = u :=
  labels2222.encode_decode

end PrincipalNullity
