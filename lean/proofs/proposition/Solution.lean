import Target
import Family222
import Family223
import Family224
import Family233
import Family2222
import Family2223

private def familyFor (minimum : List ℕ → ℕ) (p : List ℕ) (lower cutoff : ℕ) : Prop :=
  let product := p.prod
  let value (t : ℕ) := minimum (p ++ [t])
  (∀ t : ℕ, 1 ≤ t → value t ≠ 0 → lower ≤ t ∧ t ≤ product - cutoff) ∧
  (∀ t : ℕ, 1 ≤ t → value t ≤ value (product / 2))

private def allFamiliesFor (minimum : List ℕ → ℕ) : Prop :=
  familyFor minimum [2, 2, 2] 2 2 ∧
  familyFor minimum [2, 2, 3] 2 2 ∧
  familyFor minimum [2, 2, 4] 2 2 ∧
  familyFor minimum [2, 3, 3] 2 2 ∧
  familyFor minimum [2, 2, 2, 2] 1 1 ∧
  familyFor minimum [2, 2, 2, 3] 1 1

private noncomputable def frozenMinimum (dimensions : List ℕ) : ℕ :=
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

private theorem minimum_eq : PrincipalNullity.principalMinimum = frozenMinimum := rfl

private theorem familyFor_named (p : List ℕ) (lower cutoff : ℕ)
    (h : PrincipalNullity.familyClaim p lower cutoff) :
    familyFor PrincipalNullity.principalMinimum p lower cutoff := h

private theorem allFamiliesNamed : allFamiliesFor PrincipalNullity.principalMinimum :=
  ⟨familyFor_named _ _ _ PrincipalNullity.familyClaim_222,
    familyFor_named _ _ _ PrincipalNullity.familyClaim_223,
    familyFor_named _ _ _ PrincipalNullity.familyClaim_224,
    familyFor_named _ _ _ PrincipalNullity.familyClaim_233,
    familyFor_named _ _ _ PrincipalNullity.familyClaim_2222,
    familyFor_named _ _ _ PrincipalNullity.familyClaim_2223⟩

private theorem allFamiliesFrozen : allFamiliesFor frozenMinimum :=
  minimum_eq ▸ allFamiliesNamed

private theorem target_eq : allFamiliesFor frozenMinimum = wishpool_target_prop := by
  unfold allFamiliesFor familyFor wishpool_target_prop
  dsimp only [frozenMinimum]


theorem wishpool_solution : wishpool_target_prop :=
  target_eq ▸ allFamiliesFrozen
