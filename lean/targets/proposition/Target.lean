import Mathlib

def wishpool_target_prop : Prop :=
  let principalMinimum (dimensions : List ℕ) : ℕ :=
    let Index := (i : Fin dimensions.length) → Fin (dimensions.get i)
    let Row := Σ i : Fin dimensions.length, Fin (dimensions.get i) × Fin (dimensions.get i)
    let principalNullity (state : Index → ℂ) : ℕ :=
      let contraction : (Index → ℂ) →ₗ[ℂ] (Row → ℂ) :=
        LinearMap.pi fun row : Row =>
          Finset.sum (Finset.univ : Finset Index) fun x =>
            if x row.1 = row.2.1 then
              state x • (LinearMap.proj (Function.update x row.1 row.2.2) :
                (Index → ℂ) →ₗ[ℂ] ℂ)
            else 0
      Module.finrank ℂ (LinearMap.ker contraction)
    sInf (Set.range principalNullity)
  let familyClaim (fixedDimensions : List ℕ) (lower cutoff : ℕ) : Prop :=
    let product := fixedDimensions.prod
    let principalValue (lastDim : ℕ) := principalMinimum (fixedDimensions ++ [lastDim])
    (∀ lastDim : ℕ, 1 ≤ lastDim → principalValue lastDim ≠ 0 →
      lower ≤ lastDim ∧ lastDim ≤ product - cutoff) ∧
    (∀ lastDim : ℕ, 1 ≤ lastDim → principalValue lastDim ≤ principalValue (product / 2))
  familyClaim [2, 2, 2] 2 2 ∧
  familyClaim [2, 2, 3] 2 2 ∧
  familyClaim [2, 2, 4] 2 2 ∧
  familyClaim [2, 3, 3] 2 2 ∧
  familyClaim [2, 2, 2, 2] 1 1 ∧
  familyClaim [2, 2, 2, 3] 1 1
