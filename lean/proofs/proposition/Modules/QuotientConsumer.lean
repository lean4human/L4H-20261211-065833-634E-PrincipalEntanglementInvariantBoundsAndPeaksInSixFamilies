import QuotientModel
import QuotientMinorBridge
import QuotientData222

theorem QuotientWitness.seed20_inverse :
    let w := QuotientWitness.f222_t1
    let X := w.state 7
    let F := w.action [2,2,2] 7
    let cols := w.columnPair (by decide)
      (show ∀ i : Fin w.order, w.col i < 7 * w.t from by decide)
    QuotientModel.checkInverse w.inverse
      ((QuotientModel.minor X F cols).map (fun z : ℤ => (z : ZMod 101))) = true := by
  decide +kernel

theorem QuotientModel.principalMinimum_le_of_checked_block
    (dimensions : List ℕ) (state : PrincipalNullity.Index dimensions → ℤ)
    {t b r : ℕ}
    (rows : ((Fin t × Fin t) ⊕ Fin r) → PrincipalNullity.Row dimensions)
    (cols : ((Fin t × Fin t) ⊕ Fin r) → PrincipalNullity.Index dimensions)
    (X : Matrix (Fin (t+b)) (Fin t) ℤ)
    (F : Fin r → Fin (t+b) → Fin t → ℤ)
    (extra : Fin r → Fin b × Fin t)
    (B : Matrix (Fin r) (Fin r) (ZMod 101))
    (hblock : (PrincipalNullity.contractionMatrix dimensions state).submatrix rows cols =
      Matrix.fromBlocks 1 (QuotientModel.upperRight X extra)
        (QuotientModel.lowerLeft F) (QuotientModel.lowerRight F extra))
    (hinv : QuotientModel.checkInverse B
      ((QuotientModel.minor X F extra).map (fun z : ℤ => (z : ZMod 101))) = true) :
    PrincipalNullity.principalMinimum dimensions ≤ dimensions.prod - (t*t + r) := by
  have h := QuotientModel.checkInverse_sound _ _ hinv
  rw [QuotientModel.minor_eq_schur] at h
  have h' : B * ((QuotientModel.lowerRight F extra -
      QuotientModel.lowerLeft F * QuotientModel.upperRight X extra).submatrix id id).map
      (fun z : ℤ => (z : ZMod 101)) = 1 := h
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    PrincipalNullity.principalMinimum_le_of_quotient_minor dimensions state
      rows cols _ _ _ hblock id id B h'


