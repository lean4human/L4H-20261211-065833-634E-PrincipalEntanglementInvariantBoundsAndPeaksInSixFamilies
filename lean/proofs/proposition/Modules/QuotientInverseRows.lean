import QuotientModel

namespace QuotientModel

def checkInverseRow {r : ℕ} (B A : Matrix (Fin r) (Fin r) (ZMod 101))
    (i : Fin r) : Bool :=
  (List.ofFn fun j : Fin r =>
    decide ((List.ofFn fun k : Fin r => B i k * A k j).sum =
      if i = j then (1 : ZMod 101) else 0)).all id

theorem checkInverse_of_rows {r : ℕ} (B A : Matrix (Fin r) (Fin r) (ZMod 101))
    (h : ∀ i, checkInverseRow B A i = true) : checkInverse B A = true := by
  change (List.ofFn (checkInverseRow B A)).all id = true
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
  exact h i

end QuotientModel
