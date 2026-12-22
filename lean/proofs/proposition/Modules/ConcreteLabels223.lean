import GenericQuotientLabels

namespace PrincipalNullity

private abbrev dims223 : List ℕ := [2,2,3]

private theorem digitSize_pos : ∀ i : Fin dims223.length, 0 < dims223.get i := by
  decide +kernel

private def decode223 (u : Fin 12) : Index dims223 :=
  fun i => ⟨u.val / (dims223.drop (i.val + 1)).prod % dims223.get i,
    Nat.mod_lt _ (digitSize_pos i)⟩

private def encode223 (x : Index dims223) : Fin 12 :=
  ⟨6 * (x 0).val + 3 * (x 1).val + (x 2).val, by
    have h0 : (x 0).val < 2 := (x 0).isLt
    have h1 : (x 1).val < 2 := (x 1).isLt
    have h2 : (x 2).val < 3 := (x 2).isLt
    omega⟩

private theorem rowSite_lt :
    ∀ r : Fin 17, (QuotientWitness.decodeRow dims223 r.val).1 < dims223.length := by
  decide +kernel

private def rowSite (r : Fin 17) : Fin dims223.length :=
  ⟨(QuotientWitness.decodeRow dims223 r.val).1, rowSite_lt r⟩

private theorem rowDigits_lt : ∀ r : Fin 17,
    (QuotientWitness.decodeRow dims223 r.val).2.1 < dims223.get (rowSite r) ∧
      (QuotientWitness.decodeRow dims223 r.val).2.2 < dims223.get (rowSite r) := by
  decide +kernel

private def row223 (r : Fin 17) : Row dims223 :=
  ⟨rowSite r, ⟨(QuotientWitness.decodeRow dims223 r.val).2.1, (rowDigits_lt r).1⟩,
    ⟨(QuotientWitness.decodeRow dims223 r.val).2.2, (rowDigits_lt r).2⟩⟩

private theorem encode_decode223 : ∀ u : Fin 12, encode223 (decode223 u) = u := by
  decide +kernel

def labels223 : QuotientLabels dims223 where
  rowCount := 17
  row := row223
  encode := encode223
  decode := decode223
  encode_decode := encode_decode223
  decode_row := by
    intro i
    revert i
    decide +kernel
  decode_digit := by decide +kernel
  encode_update := by decide +kernel

end PrincipalNullity
