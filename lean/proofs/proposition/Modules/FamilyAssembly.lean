import FamilyArithmetic

open scoped BigOperators

namespace PrincipalNullity

def finiteUpper (p : List ℕ) (q : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t < p.prod →
    principalMinimum (p ++ [t]) ≤ profile p.prod q t

end PrincipalNullity
