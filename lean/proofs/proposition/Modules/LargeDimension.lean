import PrincipalContraction

open scoped BigOperators

namespace PrincipalNullity

private def lastSite (p : List ℕ) (t : ℕ) : Fin (p ++ [t]).length :=
  ⟨p.length, by simp⟩

private def prefixSite (p : List ℕ) (t : ℕ) (i : Fin p.length) :
    Fin (p ++ [t]).length :=
  ⟨i.val, by simp⟩

private theorem lastDimension (p : List ℕ) (t : ℕ) :
    (p ++ [t]).get (lastSite p t) = t := by
  simp [List.get_eq_getElem, lastSite, List.getElem_append_right]

private theorem prefixDimension (p : List ℕ) (t : ℕ) (i : Fin p.length) :
    (p ++ [t]).get (prefixSite p t i) = p.get i := by
  simp [List.get_eq_getElem, prefixSite, List.getElem_append_left, i.isLt]

private def prefixIndex (p : List ℕ) (t : ℕ) (x : Index (p ++ [t])) : Index p :=
  fun i => Fin.cast (prefixDimension p t i) (x (prefixSite p t i))

private theorem prefixIndex_update (p : List ℕ) (t : ℕ)
    (x : Index (p ++ [t])) (a : Fin ((p ++ [t]).get (lastSite p t))) :
    prefixIndex p t (Function.update x (lastSite p t) a) = prefixIndex p t x := by
  funext i
  have hne : prefixSite p t i ≠ lastSite p t := by
    intro he
    have hval := congrArg Fin.val he
    exact (Nat.ne_of_lt i.isLt) hval
  simp only [prefixIndex, Function.update_of_ne hne]

private theorem index_eq_of_prefix_last (p : List ℕ) (t : ℕ)
    {x y : Index (p ++ [t])} (hp : prefixIndex p t x = prefixIndex p t y)
    (hl : x (lastSite p t) = y (lastSite p t)) : x = y := by
  funext j
  by_cases hj : j.val < p.length
  · let i : Fin p.length := ⟨j.val, hj⟩
    have hv := congrArg Fin.val (congrFun hp i)
    have he : prefixSite p t i = j := Fin.ext rfl
    change (x (prefixSite p t i)).val = (y (prefixSite p t i)).val at hv
    exact Fin.ext (he ▸ hv)
  · have hlt : j.val < p.length + 1 := by simpa using j.isLt
    have he : j = lastSite p t := Fin.ext (by change j.val = p.length; omega)
    cases he
    exact hl

/-- Place one unit entry for each prefix coordinate in a distinct last-site column. -/
theorem exists_injective_contraction_of_prod_le
    (p : List ℕ) (t : ℕ) (ht : p.prod ≤ t) :
    ∃ state : Index (p ++ [t]) → ℂ, Function.Injective (contraction (p ++ [t]) state) := by
  classical
  let label := Fintype.equivFinOfCardEq (card_index p)
  let encode (u : Index p) : Fin ((p ++ [t]).get (lastSite p t)) :=
    Fin.cast (lastDimension p t).symm (Fin.castLE ht (label u))
  have hecode : Function.Injective encode := by
    intro u v h
    apply label.injective
    apply Fin.ext
    exact congrArg (fun x : Fin ((p ++ [t]).get (lastSite p t)) => x.val) h
  let state (x : Index (p ++ [t])) : ℂ :=
    if x (lastSite p t) = encode (prefixIndex p t x) then 1 else 0
  have coord (v : Index (p ++ [t]) → ℂ) (y : Index (p ++ [t])) :
      contraction (p ++ [t]) state v
        ⟨lastSite p t, (encode (prefixIndex p t y), y (lastSite p t))⟩ = v y := by
    let a := encode (prefixIndex p t y)
    let x₀ := Function.update y (lastSite p t) a
    have hx₀ : x₀ (lastSite p t) = a := Function.update_self _ _ _
    have hpx₀ : prefixIndex p t x₀ = prefixIndex p t y :=
      prefixIndex_update p t y a
    have hupdate : Function.update x₀ (lastSite p t) (y (lastSite p t)) = y := by
      apply index_eq_of_prefix_last p t
      · rw [prefixIndex_update, hpx₀]
      · exact Function.update_self _ _ _
    rw [contraction_apply]
    change (∑ x : Index (p ++ [t]), if x (lastSite p t) = a then
      state x * v (Function.update x (lastSite p t) (y (lastSite p t))) else 0) = v y
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀, state, hpx₀, a, hupdate]
    · intro x _ hne
      by_cases hx : x (lastSite p t) = a
      · have hzero : x (lastSite p t) ≠ encode (prefixIndex p t x) := by
          intro h
          have hprefix : prefixIndex p t x = prefixIndex p t y :=
            hecode (h.symm.trans hx)
          exact hne (index_eq_of_prefix_last p t (hprefix.trans hpx₀.symm) (hx.trans hx₀.symm))
        rw [ite_eq_left hx]
        change (if x (lastSite p t) = encode (prefixIndex p t x) then (1 : ℂ) else 0) * _ = 0
        rw [ite_eq_right hzero, zero_mul]
      · simp [hx]
    · simp
  refine ⟨state, fun v w h => ?_⟩
  funext y
  rw [← coord v y, ← coord w y, h]

theorem principalMinimum_eq_zero_of_ge_prefix
    (p : List ℕ) (t : ℕ) (ht : p.prod ≤ t) :
    principalMinimum (p ++ [t]) = 0 := by
  obtain ⟨state, h⟩ := exists_injective_contraction_of_prod_le p t ht
  have hz : principalNullity (p ++ [t]) state = 0 := by
    unfold principalNullity
    rw [LinearMap.ker_eq_bot_of_injective h, finrank_bot]
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le ⟨state, hz⟩

end PrincipalNullity
