import FamilyAssembly
import Seed20Coordinates
import ExactCase222t2
import ExactCase222t3t4
import ExactCase222t5t7

open scoped BigOperators

namespace PrincipalNullity

theorem finiteUpper_222 : finiteUpper [2,2,2] 9 := by
  intro t ht hlt
  change t < 8 at hlt
  interval_cases t
  · exact le_of_eq seed20_principalMinimum_eq_zero
  · exact le_of_eq principalMinimum_222t2_eq_three
  · exact le_of_eq principalMinimum_222t3_eq_six
  · exact le_of_eq principalMinimum_222t4_eq_seven
  · exact le_of_eq principalMinimum_222t5_eq_six
  · exact le_of_eq principalMinimum_222t6_eq_three
  · exact le_of_eq principalMinimum_222t7_eq_zero

theorem principalMinimum_222_eq_profile (t : ℕ) (ht : 1 ≤ t) :
    principalMinimum ([2,2,2] ++ [t]) = 8 * t - (t^2 + 9) := by
  refine principalMinimum_eq_profile_of_finite_upper [2,2,2] 9 ?_ (by decide)
    finiteUpper_222 t ht
  intro i
  fin_cases i <;> decide

theorem familyClaim_222 : familyClaim [2,2,2] 2 2 :=
  familyClaim_of_profile [2,2,2] 2 2 9 (by decide) (by decide)
    (fun _ ht hn => profile_support_two (by decide) (by decide) ht hn)
    principalMinimum_222_eq_profile

end PrincipalNullity
