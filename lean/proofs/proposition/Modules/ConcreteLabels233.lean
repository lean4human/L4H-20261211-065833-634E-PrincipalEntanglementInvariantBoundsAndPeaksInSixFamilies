import GenericQuotientLabels

namespace PrincipalNullity

private abbrev dims233 : List ℕ := [2,3,3]

private theorem digitSize_pos : ∀ i : Fin dims233.length, 0 < dims233.get i := by
  decide +kernel

private def decode233 (u : Fin 18) : Index dims233 :=
  fun i => ⟨u.val / (dims233.drop (i.val + 1)).prod % dims233.get i,
    Nat.mod_lt _ (digitSize_pos i)⟩

private def encode233 (x : Index dims233) : Fin 18 :=
  ⟨9 * (x 0).val + 3 * (x 1).val + (x 2).val, by
    have h0 : (x 0).val < 2 := (x 0).isLt
    have h1 : (x 1).val < 3 := (x 1).isLt
    have h2 : (x 2).val < 3 := (x 2).isLt
    omega⟩

private theorem rowSite_lt :
    ∀ r : Fin 22, (QuotientWitness.decodeRow dims233 r.val).1 < dims233.length := by
  decide +kernel

private def rowSite (r : Fin 22) : Fin dims233.length :=
  ⟨(QuotientWitness.decodeRow dims233 r.val).1, rowSite_lt r⟩

private theorem rowDigits_lt : ∀ r : Fin 22,
    (QuotientWitness.decodeRow dims233 r.val).2.1 < dims233.get (rowSite r) ∧
      (QuotientWitness.decodeRow dims233 r.val).2.2 < dims233.get (rowSite r) := by
  decide +kernel

private def row233 (r : Fin 22) : Row dims233 :=
  ⟨rowSite r, ⟨(QuotientWitness.decodeRow dims233 r.val).2.1, (rowDigits_lt r).1⟩,
    ⟨(QuotientWitness.decodeRow dims233 r.val).2.2, (rowDigits_lt r).2⟩⟩

private theorem encode_decode233 : ∀ u : Fin 18, encode233 (decode233 u) = u := by
  decide +kernel

def labels233 : QuotientLabels dims233 where
  rowCount := 22
  row := row233
  encode := encode233
  decode := decode233
  encode_decode := encode_decode233
  decode_row := by
    intro i
    revert i
    decide +kernel
  decode_digit := by decide +kernel
  encode_update := by decide +kernel

end PrincipalNullity
