import PrincipalContraction

open scoped BigOperators

namespace PrincipalNullity

/-- One trace difference for each site different from the designated reference. -/
noncomputable def diagonalRelations (dimensions : List ℕ) (ref : Fin dimensions.length) :
    (Row dimensions → ℂ) →ₗ[ℂ] ({i : Fin dimensions.length // i ≠ ref} → ℂ) :=
  LinearMap.pi fun i =>
    (∑ a : Fin (dimensions.get i.1), LinearMap.proj (⟨i.1,a,a⟩ : Row dimensions)) -
      ∑ a : Fin (dimensions.get ref), LinearMap.proj (⟨ref,a,a⟩ : Row dimensions)

theorem diagonalRelations_apply (dimensions : List ℕ) (ref : Fin dimensions.length)
    (y : Row dimensions → ℂ) (i : {j : Fin dimensions.length // j ≠ ref}) :
    diagonalRelations dimensions ref y i =
      (∑ a : Fin (dimensions.get i.1), y ⟨i.1,a,a⟩) -
        ∑ a : Fin (dimensions.get ref), y ⟨ref,a,a⟩ := by
  simp [diagonalRelations]

theorem diagonalRelations_surjective (dimensions : List ℕ) (ref : Fin dimensions.length)
    (hd : ∀ i : Fin dimensions.length, 0 < dimensions.get i) :
    Function.Surjective (diagonalRelations dimensions ref) := by
  classical
  intro z
  let y : Row dimensions → ℂ := fun row =>
    if h : row.1 ≠ ref then
      if row.2.1.val = 0 ∧ row.2.2.val = 0 then z ⟨row.1,h⟩ else 0
    else 0
  refine ⟨y, ?_⟩
  funext i
  rw [diagonalRelations_apply]
  have hprimary : (∑ a : Fin (dimensions.get i.1), y ⟨i.1,a,a⟩) = z i := by
    let a₀ : Fin (dimensions.get i.1) := ⟨0, hd i.1⟩
    rw [Finset.sum_eq_single a₀]
    · simp [y, i.prop, a₀]
    · intro a _ ha
      have hne : a.val ≠ 0 := fun h => ha (Fin.ext h)
      simp [y, i.prop, hne]
    · simp
  have href : (∑ a : Fin (dimensions.get ref), y ⟨ref,a,a⟩) = 0 := by
    simp [y]
  rw [hprimary, href, sub_zero]

theorem contraction_range_le_relations_ker (dimensions : List ℕ)
    (ref : Fin dimensions.length) (state : Index dimensions → ℂ) :
    LinearMap.range (contraction dimensions state) ≤ LinearMap.ker (diagonalRelations dimensions ref) := by
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  funext i
  simp only [diagonalRelations_apply, contraction_diagonal_sum, sub_self, Pi.zero_apply]

theorem contraction_rank_le (dimensions : List ℕ)
    (ref : Fin dimensions.length) (hd : ∀ i : Fin dimensions.length, 0 < dimensions.get i)
    (state : Index dimensions → ℂ) :
    Module.finrank ℂ (LinearMap.range (contraction dimensions state)) ≤
      (∑ i : Fin dimensions.length, (dimensions.get i)^2) - (dimensions.length - 1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (diagonalRelations dimensions ref)
  rw [LinearMap.range_eq_top.mpr (diagonalRelations_surjective dimensions ref hd),
    finrank_top, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, card_row] at h
  have hm := Submodule.finrank_mono (contraction_range_le_relations_ker dimensions ref state)
  omega

theorem principalNullity_lower (dimensions : List ℕ)
    (ref : Fin dimensions.length) (hd : ∀ i : Fin dimensions.length, 0 < dimensions.get i)
    (state : Index dimensions → ℂ) :
    dimensions.prod - ((∑ i : Fin dimensions.length, (dimensions.get i)^2) -
      (dimensions.length - 1)) ≤ principalNullity dimensions state := by
  have h := LinearMap.finrank_range_add_finrank_ker (contraction dimensions state)
  rw [Module.finrank_fintype_fun_eq_card, card_index] at h
  have hr := contraction_rank_le dimensions ref hd state
  unfold principalNullity
  omega

theorem principalMinimum_lower (dimensions : List ℕ)
    (ref : Fin dimensions.length) (hd : ∀ i : Fin dimensions.length, 0 < dimensions.get i) :
    dimensions.prod - ((∑ i : Fin dimensions.length, (dimensions.get i)^2) -
      (dimensions.length - 1)) ≤ principalMinimum dimensions := by
  unfold principalMinimum
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨state, rfl⟩
  exact principalNullity_lower dimensions ref hd state

end PrincipalNullity
