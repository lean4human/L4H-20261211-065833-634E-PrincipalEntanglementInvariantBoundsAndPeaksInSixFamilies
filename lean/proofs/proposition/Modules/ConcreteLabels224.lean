import GenericQuotientLabels

namespace PrincipalNullity

private abbrev dims224 : List ℕ := [2,2,4]

private theorem digitSize_pos : ∀ i : Fin dims224.length, 0 < dims224.get i := by
  decide +kernel

private def decode224 (u : Fin 16) : Index dims224 :=
  fun i => ⟨u.val / (dims224.drop (i.val + 1)).prod % dims224.get i,
    Nat.mod_lt _ (digitSize_pos i)⟩

private def encode224 (x : Index dims224) : Fin 16 :=
  ⟨8 * (x 0).val + 4 * (x 1).val + (x 2).val, by
    have h0 : (x 0).val < 2 := (x 0).isLt
    have h1 : (x 1).val < 2 := (x 1).isLt
    have h2 : (x 2).val < 4 := (x 2).isLt
    omega⟩

private theorem rowSite_lt :
    ∀ r : Fin 24, (QuotientWitness.decodeRow dims224 r.val).1 < dims224.length := by
  decide +kernel

private def rowSite (r : Fin 24) : Fin dims224.length :=
  ⟨(QuotientWitness.decodeRow dims224 r.val).1, rowSite_lt r⟩

private theorem rowDigits_lt : ∀ r : Fin 24,
    (QuotientWitness.decodeRow dims224 r.val).2.1 < dims224.get (rowSite r) ∧
      (QuotientWitness.decodeRow dims224 r.val).2.2 < dims224.get (rowSite r) := by
  decide +kernel

private def row224 (r : Fin 24) : Row dims224 :=
  ⟨rowSite r, ⟨(QuotientWitness.decodeRow dims224 r.val).2.1, (rowDigits_lt r).1⟩,
    ⟨(QuotientWitness.decodeRow dims224 r.val).2.2, (rowDigits_lt r).2⟩⟩

private theorem encode_decode224 : ∀ u : Fin 16, encode224 (decode224 u) = u := by
  decide +kernel

def labels224 : QuotientLabels dims224 where
  rowCount := 24
  row := row224
  encode := encode224
  decode := decode224
  encode_decode := encode_decode224
  decode_row := by
    intro i
    revert i
    decide +kernel
  decode_digit := by decide +kernel
  encode_update := by decide +kernel

end PrincipalNullity
