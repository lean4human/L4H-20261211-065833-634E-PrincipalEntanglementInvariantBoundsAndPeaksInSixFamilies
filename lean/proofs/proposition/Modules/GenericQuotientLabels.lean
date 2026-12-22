import LabelledQuotientBlock
import QuotientConsumer

open scoped BigOperators Matrix

namespace PrincipalNullity

/-- The arithmetic convention for one prefix, independent of appended dimension
and of the matrix entries in a witness. -/
structure QuotientLabels (dims : List ℕ) where
  rowCount : ℕ
  row : Fin rowCount → Row dims
  encode : Index dims → Fin dims.prod
  decode : Fin dims.prod → Index dims
  encode_decode : ∀ u, encode (decode u) = u
  decode_row : ∀ i, QuotientWitness.decodeRow dims i.val =
    ((row i).1.val, (row i).2.1.val, (row i).2.2.val)
  decode_digit : ∀ (i : Fin dims.length) (u : Fin dims.prod),
    u.val / (dims.drop (i.val + 1)).prod % dims.getD i.val 0 = (decode u i).val
  encode_update : ∀ (i : Fin dims.length) (u : Fin dims.prod) (a : Fin (dims.get i)),
    let stride := (dims.drop (i.val + 1)).prod
    (encode (Function.update (decode u) i a)).val =
      u.val - (decode u i).val * stride + a.val * stride

def QuotientLabels.witnessRow {dims : List ℕ} (L : QuotientLabels dims)
    (w : QuotientWitness) (hRows : ∀ i : Fin w.order, w.row i < L.rowCount)
    (i : Fin w.order) : Row dims :=
  L.row ⟨w.row i, hRows i⟩

def QuotientLabels.encodeFor {dims : List ℕ} (L : QuotientLabels dims)
    {t b : ℕ} (hP : t+b = dims.prod) (x : Index dims) : Fin (t+b) :=
  Fin.cast hP.symm (L.encode x)

def QuotientLabels.decodeFor {dims : List ℕ} (L : QuotientLabels dims)
    {t b : ℕ} (hP : t+b = dims.prod) (u : Fin (t+b)) : Index dims :=
  L.decode (Fin.cast hP u)

theorem QuotientLabels.encode_decodeFor {dims : List ℕ} (L : QuotientLabels dims)
    {t b : ℕ} (hP : t+b = dims.prod) (u : Fin (t+b)) :
    L.encodeFor hP (L.decodeFor hP u) = u := by
  simp only [QuotientLabels.encodeFor, QuotientLabels.decodeFor, L.encode_decode]
  exact Fin.ext rfl

theorem QuotientLabels.action_eq {dims : List ℕ} (L : QuotientLabels dims)
    (w : QuotientWitness) (b : ℕ) (hP : w.t+b = dims.prod)
    (hRows : ∀ i : Fin w.order, w.row i < L.rowCount)
    (i : Fin w.order) (u : Fin (w.t+b)) (k : Fin w.t) :
    w.action dims b i u k =
      if (L.decodeFor hP u) (L.witnessRow w hRows i).1 = (L.witnessRow w hRows i).2.2 then
        w.state b (L.encodeFor hP (Function.update (L.decodeFor hP u)
          (L.witnessRow w hRows i).1 (L.witnessRow w hRows i).2.1)) k else 0 := by
  let row := L.witnessRow w hRows i
  have hd : QuotientWitness.decodeRow dims (w.row i) =
      (row.1.val, row.2.1.val, row.2.2.val) := L.decode_row ⟨w.row i, hRows i⟩
  have hg : u.val / (dims.drop (row.1.val + 1)).prod % dims.getD row.1.val 0 =
      (L.decodeFor hP u row.1).val := L.decode_digit row.1 (Fin.cast hP u)
  change w.action dims b i u k =
    if L.decodeFor hP u row.1 = row.2.2 then
      w.state b (L.encodeFor hP (Function.update (L.decodeFor hP u) row.1 row.2.1)) k else 0
  unfold QuotientWitness.action
  rw [hd]
  dsimp only
  rw [hg]
  by_cases h : L.decodeFor hP u row.1 = row.2.2
  · have hv := congrArg Fin.val h
    have hu : (L.encodeFor hP (Function.update (L.decodeFor hP u) row.1 row.2.1)).val =
        u.val - row.2.2.val * (dims.drop (row.1.val + 1)).prod +
          row.2.1.val * (dims.drop (row.1.val + 1)).prod := by
      have hu := L.encode_update row.1 (Fin.cast hP u) row.2.1
      change (L.decode (Fin.cast hP u) row.1).val = row.2.2.val at hv
      simpa only [QuotientLabels.encodeFor, QuotientLabels.decodeFor, Fin.val_cast, hv] using hu
    rw [ite_eq_left hv, ite_eq_left h, ← hu]
    rw [dite_eq_left (L.encodeFor hP _).isLt]
  · have hv : (L.decodeFor hP u row.1).val ≠ row.2.2.val := fun e => h (Fin.ext e)
    rw [ite_eq_right hv, ite_eq_right h]

theorem witness_state_identity (w : QuotientWitness) (b : ℕ) (i j : Fin w.t) :
    w.state b (Fin.castAdd b i) j = if i = j then 1 else 0 := by
  unfold QuotientWitness.state
  simp only [Fin.val_castAdd, ite_eq_left i.isLt, Fin.ext_iff]

theorem principalMinimum_le_of_labelled_witness
    (dims : List ℕ) (L : QuotientLabels dims) (w : QuotientWitness) (b : ℕ)
    (hP : w.t+b = dims.prod) (ht : 0 < w.t)
    (hRows : ∀ i : Fin w.order, w.row i < L.rowCount)
    (hCols : ∀ j : Fin w.order, w.col j < b*w.t)
    (hInv : QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor (w.state b) (w.action dims b) (w.columnPair ht hCols)).map
        (fun z : ℤ => (z : ZMod 101))) = true) :
    principalMinimum (dims ++ [w.t]) ≤ dims.prod * w.t - (w.t*w.t + w.order) := by
  let X := w.state b
  let F := w.action dims b
  let rows := L.witnessRow w hRows
  let cols := w.columnPair ht hCols
  let encode := L.encodeFor hP
  let decode := L.decodeFor hP
  have hblock := labelled_quotient_block dims X encode decode (L.encode_decodeFor hP) rows cols F
    (witness_state_identity w b) (L.action_eq w b hP hRows)
  have h := QuotientModel.principalMinimum_le_of_checked_block
    (dims ++ [w.t]) (labelledState dims X encode)
    (labelledRows dims w.t w.order rows) (labelledColumns dims decode cols)
    X F cols w.inverse hblock hInv
  simpa only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] using h

end PrincipalNullity
