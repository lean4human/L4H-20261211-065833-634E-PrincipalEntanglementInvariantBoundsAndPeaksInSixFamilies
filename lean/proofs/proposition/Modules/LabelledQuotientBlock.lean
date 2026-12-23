import AppendedCoordinates
import QuotientModel

open scoped BigOperators Matrix

namespace PrincipalNullity

def labelledRows (p : List ℕ) (t r : ℕ) (selected : Fin r → Row p) :
    ((Fin t × Fin t) ⊕ Fin r) → Row (p ++ [t]) :=
  Sum.elim (appendedRow p t) (carriedRow p t ∘ selected)

def labelledColumns (p : List ℕ) {t b r : ℕ}
    (decode : Fin (t+b) → Index p) (extra : Fin r → Fin b × Fin t) :
    ((Fin t × Fin t) ⊕ Fin r) → Index (p ++ [t]) :=
  Sum.elim
    (fun ab => labelledColumn p decode (Fin.castAdd b ab.1, ab.2))
    (fun j => labelledColumn p decode (Fin.natAdd t (extra j).1, (extra j).2))

theorem labelled_quotient_block (p : List ℕ) {t b r : ℕ}
    (X : Matrix (Fin (t+b)) (Fin t) ℤ)
    (encode : Index p → Fin (t+b)) (decode : Fin (t+b) → Index p)
    (inverse : ∀ u, encode (decode u) = u)
    (selected : Fin r → Row p) (extra : Fin r → Fin b × Fin t)
    (F : Fin r → Fin (t+b) → Fin t → ℤ)
    (hI : ∀ i j : Fin t, X (Fin.castAdd b i) j = if i = j then 1 else 0)
    (hAction : ∀ i u k, F i u k =
      if decode u (selected i).1 = (selected i).2.2 then
        X (encode (Function.update (decode u) (selected i).1 (selected i).2.1)) k else 0) :
    (contractionMatrix (p ++ [t]) (labelledState p X encode)).submatrix
        (labelledRows p t r selected) (labelledColumns p decode extra) =
      Matrix.fromBlocks 1 (QuotientModel.upperRight X extra) (QuotientModel.lowerLeft F)
        (QuotientModel.lowerRight F extra) := by
  ext i j
  cases i with
  | inl ab =>
    cases j with
    | inl uv =>
      change contractionMatrix (p ++ [t]) (labelledState p X encode) (appendedRow p t ab)
        (labelledColumn p decode (Fin.castAdd b uv.1, uv.2)) =
          (1 : Matrix (Fin t × Fin t) (Fin t × Fin t) ℤ) ab uv
      rw [matrix_appendedRow_labelledColumn _ _ _ _ inverse, hI]
      by_cases h : uv.2 = ab.2
      · simp [h, Matrix.one_apply, Prod.ext_iff, eq_comm]
      · have hn : ab ≠ uv := fun he => h ((congrArg Prod.snd he).symm)
        rw [ite_eq_right h, Matrix.one_apply, ite_eq_right hn]
    | inr v =>
      change contractionMatrix (p ++ [t]) (labelledState p X encode) (appendedRow p t ab)
        (labelledColumn p decode (Fin.natAdd t (extra v).1, (extra v).2)) =
          QuotientModel.upperRight X extra ab v
      rw [matrix_appendedRow_labelledColumn _ _ _ _ inverse]
      rfl
  | inr u =>
    cases j with
    | inl ab =>
      change contractionMatrix (p ++ [t]) (labelledState p X encode) (carriedRow p t (selected u))
        (labelledColumn p decode (Fin.castAdd b ab.1, ab.2)) = QuotientModel.lowerLeft F u ab
      rw [matrix_carriedRow_labelledColumn, QuotientModel.lowerLeft, hAction]
    | inr v =>
      change contractionMatrix (p ++ [t]) (labelledState p X encode) (carriedRow p t (selected u))
        (labelledColumn p decode (Fin.natAdd t (extra v).1, (extra v).2)) =
          QuotientModel.lowerRight F extra u v
      rw [matrix_carriedRow_labelledColumn, QuotientModel.lowerRight, hAction]

end PrincipalNullity
