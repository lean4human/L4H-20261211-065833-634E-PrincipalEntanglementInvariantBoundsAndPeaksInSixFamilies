import FiniteMinorTable

namespace QuotientModel

def natEntry {r : ℕ} (entries : Array ℕ) (i j : Fin r) : ℕ :=
  (entries[i.val * r + j.val]?).getD 0

def natProductRow {r : ℕ} (left right : Array ℕ) (i : Fin r) : Prop :=
  ∀ j : Fin r,
    ((List.ofFn fun k : Fin r => natEntry left i k * natEntry right k j).sum) % 101 =
      if i = j then 1 else 0

theorem checkInverseRow_of_nat {r : ℕ} (left right : Array ℕ) (i : Fin r)
    (h : natProductRow left right i) :
    checkInverseRow (residueTable left) (residueTable right) i = true := by
  unfold checkInverseRow
  apply List.all_eq_true.mpr
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  simp only [id_eq, decide_eq_true_eq]
  have hj := congrArg (fun n : ℕ => (n : ZMod 101)) (h j)
  simp only [ZMod.natCast_mod, Fin.sum_ofFn, Nat.cast_sum, Nat.cast_mul] at hj
  simpa only [Fin.sum_ofFn, residueTable, natEntry, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero] using hj

end QuotientModel
