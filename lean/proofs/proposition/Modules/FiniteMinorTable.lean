import QuotientInverseRows

namespace QuotientModel

def residueTable {r : ℕ} (entries : Array ℕ) : Matrix (Fin r) (Fin r) (ZMod 101) :=
  fun i j => (entries[i.val * r + j.val]?.getD 0 : ℕ)

theorem checkInverse_of_entry_table {r : ℕ}
    (B A : Matrix (Fin r) (Fin r) (ZMod 101)) (entries : Array ℕ)
    (hm : ∀ i j, A i j = residueTable entries i j)
    (hcheck : checkInverse B (residueTable entries) = true) :
    checkInverse B A = true := by
  have he : A = residueTable entries := by
    ext i j
    exact hm i j
  rw [he]
  exact hcheck

end QuotientModel
