import GenericQuotientLabels

namespace PrincipalNullity

private abbrev dims2223 : List ℕ := [2,2,2,3]

private theorem digitSize_pos : ∀ i : Fin dims2223.length, 0 < dims2223.get i := by
  decide +kernel

private def decode2223 (u : Fin 24) : Index dims2223 :=
  fun i => ⟨u.val / (dims2223.drop (i.val + 1)).prod % dims2223.get i,
    Nat.mod_lt _ (digitSize_pos i)⟩

private def encode2223 (x : Index dims2223) : Fin 24 :=
  ⟨12 * (x 0).val + 6 * (x 1).val + 3 * (x 2).val + (x 3).val, by
    have h0 : (x 0).val < 2 := (x 0).isLt
    have h1 : (x 1).val < 2 := (x 1).isLt
    have h2 : (x 2).val < 2 := (x 2).isLt
    have h3 : (x 3).val < 3 := (x 3).isLt
    omega⟩

private theorem rowSite_lt :
    ∀ r : Fin 21, (QuotientWitness.decodeRow dims2223 r.val).1 < dims2223.length := by
  decide +kernel

private def rowSite (r : Fin 21) : Fin dims2223.length :=
  ⟨(QuotientWitness.decodeRow dims2223 r.val).1, rowSite_lt r⟩

private theorem rowDigits_lt : ∀ r : Fin 21,
    (QuotientWitness.decodeRow dims2223 r.val).2.1 < dims2223.get (rowSite r) ∧
      (QuotientWitness.decodeRow dims2223 r.val).2.2 < dims2223.get (rowSite r) := by
  decide +kernel

private def row2223 (r : Fin 21) : Row dims2223 :=
  ⟨rowSite r, ⟨(QuotientWitness.decodeRow dims2223 r.val).2.1, (rowDigits_lt r).1⟩,
    ⟨(QuotientWitness.decodeRow dims2223 r.val).2.2, (rowDigits_lt r).2⟩⟩

private theorem encode_decode2223 : ∀ u : Fin 24, encode2223 (decode2223 u) = u := by
  decide +kernel

def labels2223 : QuotientLabels dims2223 where
  rowCount := 21
  row := row2223
  encode := encode2223
  decode := decode2223
  encode_decode := encode_decode2223
  decode_row := by
    intro i
    revert i
    decide +kernel
  decode_digit := by decide +kernel
  encode_update := by decide +kernel

end PrincipalNullity
