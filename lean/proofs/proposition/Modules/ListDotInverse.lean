import NatTableInverse

namespace QuotientModel

private theorem zip_product_ofFn (r : ℕ) (a b : Fin r → ℕ) :
    List.zipWith (· * ·) (List.ofFn a) (List.ofFn b) =
      List.ofFn (fun k => a k * b k) := by
  induction r with
  | zero => simp
  | succ r ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

theorem natProductRow_of_list {r : ℕ} (left right : Array ℕ) (i : Fin r)
    (row : List ℕ) (column : Fin r → List ℕ)
    (hrow : row = List.ofFn (natEntry left i))
    (hcol : ∀ j, column j = List.ofFn fun k => natEntry right k j)
    (hprod : ∀ j,
      ((List.zipWith (· * ·) row (column j)).sum) % 101 =
        if i = j then 1 else 0) :
    natProductRow left right i := by
  intro j
  simpa only [hrow, hcol j, zip_product_ofFn] using hprod j

end QuotientModel
