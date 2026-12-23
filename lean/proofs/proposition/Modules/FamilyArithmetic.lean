import PrincipalRankBound
import LargeDimension

open scoped BigOperators

namespace PrincipalNullity

abbrev prefixPenalty (p : List ℕ) : ℕ :=
  (∑ i : Fin p.length, (p.get i)^2) - p.length

abbrev profile (P q t : ℕ) : ℕ :=
  P * t - (t^2 + q)

theorem profile_zero_of_ge {P q t : ℕ} (ht : P ≤ t) : profile P q t = 0 := by
  have hmul := Nat.mul_le_mul_right t ht
  unfold profile
  rw [pow_two]
  omega

theorem profile_peak {P q t : ℕ} (hP : 2 * (P / 2) = P) :
    profile P q t ≤ profile P q (P / 2) := by
  have hP' : (2 : ℤ) * ((P / 2 : ℕ) : ℤ) = P := by exact_mod_cast hP
  have h (u : ℕ) :
      profile P q u = ((P : ℤ) * u - ((u : ℤ)^2 + q)).toNat := by
    have hcast (a b : ℕ) : ((a : ℤ) - (b : ℤ)).toNat = a - b := Int.toNat_sub a b
    rw [profile]
    exact (hcast (P * u) (u^2 + q)).symm
  rw [h t, h (P / 2)]
  apply Int.toNat_le_toNat
  have hprod := congrArg (fun x : ℤ => x * ((t : ℤ) - ((P / 2 : ℕ) : ℤ))) hP'
  nlinarith only [hprod, sq_nonneg ((t : ℤ) - ((P / 2 : ℕ) : ℤ))]

theorem profile_support_two {P q t : ℕ} (hP : 2 ≤ P) (hq : P - 1 ≤ q)
    (ht : 1 ≤ t) (hn : profile P q t ≠ 0) : 2 ≤ t ∧ t ≤ P - 2 := by
  have htP : t < P := lt_of_not_ge (fun hp => hn (profile_zero_of_ge hp))
  constructor
  · by_contra hnlo
    have he : t = 1 := by omega
    subst t
    simp only [profile, Nat.mul_one, one_pow] at hn
    omega
  · by_contra hnhi
    have hadd : P = t + 1 := by omega
    have hqt : t ≤ q := by omega
    simp only [profile, hadd, Nat.add_mul, pow_two, one_mul] at hn
    omega

theorem profile_support_one {P q t : ℕ} (ht : 1 ≤ t) (hn : profile P q t ≠ 0) :
    1 ≤ t ∧ t ≤ P - 1 :=
  ⟨ht, by have hlt : t < P := lt_of_not_ge (fun hp => hn (profile_zero_of_ge hp)); omega⟩

def familyClaim (p : List ℕ) (lower cutoff : ℕ) : Prop :=
  (∀ t : ℕ, 1 ≤ t → principalMinimum (p ++ [t]) ≠ 0 →
    lower ≤ t ∧ t ≤ p.prod - cutoff) ∧
  (∀ t : ℕ, 1 ≤ t → principalMinimum (p ++ [t]) ≤
    principalMinimum (p ++ [p.prod / 2]))

private theorem append_dim_values (p : List ℕ) (t : ℕ) :
    (∑ i : Fin (p ++ [t]).length, ((p ++ [t]).get i)^2) =
      (∑ i : Fin p.length, (p.get i)^2) + t^2 := by
  let e : Fin (p.length + 1) ≃ Fin (p ++ [t]).length :=
    finCongr (by simp)
  calc
    _ = ∑ i : Fin (p.length + 1), ((p ++ [t]).get (e i))^2 :=
      (Equiv.sum_comp e (fun i => ((p ++ [t]).get i)^2)).symm
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [e, List.get_eq_getElem, List.getElem_append_left, i.isLt]
      · simp [e, List.get_eq_getElem, Fin.last, List.getElem_append_right]

theorem principalMinimum_eq_profile_of_finite_upper (p : List ℕ) (q : ℕ)
    (hp : ∀ i : Fin p.length, 0 < p.get i)
    (hpen : (∑ i : Fin p.length, (p.get i)^2) = p.length + q)
    (hsmall : ∀ t : ℕ, 1 ≤ t → t < p.prod →
      principalMinimum (p ++ [t]) ≤ profile p.prod q t)
    (t : ℕ) (ht : 1 ≤ t) :
    principalMinimum (p ++ [t]) = profile p.prod q t := by
  by_cases hlt : t < p.prod
  · apply le_antisymm (hsmall t ht hlt)
    let last : Fin (p ++ [t]).length := ⟨p.length, by simp⟩
    have hdim (i : Fin (p ++ [t]).length) : 0 < (p ++ [t]).get i := by
      by_cases hi : i.val < p.length
      · have h := hp ⟨i.val, hi⟩
        simpa only [List.get_eq_getElem, List.getElem_append_left hi] using h
      · have hli : i.val < p.length + 1 := by simpa using i.isLt
        have he : i = last := Fin.ext (by change i.val = p.length; omega)
        subst i
        simpa [List.get_eq_getElem, last, List.getElem_append_right] using
          (show 0 < t by omega)
    have hlower := principalMinimum_lower (p ++ [t]) last hdim
    rw [List.prod_append, append_dim_values, hpen] at hlower
    simp only [List.prod_cons, List.prod_nil, mul_one, List.length_append, List.length_cons,
      List.length_nil, zero_add, Nat.add_sub_cancel] at hlower
    unfold profile
    omega
  · have hge := le_of_not_gt hlt
    rw [principalMinimum_eq_zero_of_ge_prefix p t hge, profile_zero_of_ge hge]

theorem familyClaim_of_profile (p : List ℕ) (lower cutoff q : ℕ)
    (hP : 2 * (p.prod / 2) = p.prod)
    (hcenter : 1 ≤ p.prod / 2)
    (hsupport : ∀ t : ℕ, 1 ≤ t → profile p.prod q t ≠ 0 →
      lower ≤ t ∧ t ≤ p.prod - cutoff)
    (hprofile : ∀ t : ℕ, 1 ≤ t → principalMinimum (p ++ [t]) = profile p.prod q t) :
    familyClaim p lower cutoff := by
  constructor
  · intro t ht hn
    exact hsupport t ht (by simpa only [hprofile t ht] using hn)
  · intro t ht
    rw [hprofile t ht, hprofile _ hcenter]
    exact profile_peak hP

end PrincipalNullity
