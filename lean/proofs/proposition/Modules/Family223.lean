import FamilyAssembly
import ExactCase223t1
import ExactCase223t2t4
import ExactCase223t5t8
import ExactCase223t9t11

namespace PrincipalNullity

theorem finiteUpper_223 : finiteUpper [2,2,3] 14 := by
  intro t ht hlt
  change t < 12 at hlt
  interval_cases t
  · exact le_of_eq principalMinimum_223t1_eq_zero
  · exact le_of_eq principalMinimum_223t2_eq_six
  · exact le_of_eq principalMinimum_223t3_eq_thirteen
  · exact le_of_eq principalMinimum_223t4_eq_eighteen
  · exact le_of_eq principalMinimum_223t5_eq_twentyone
  · exact le_of_eq principalMinimum_223t6_eq_twentytwo
  · exact le_of_eq principalMinimum_223t7_eq_twentyone
  · exact le_of_eq principalMinimum_223t8_eq_eighteen
  · exact le_of_eq principalMinimum_223t9_eq_thirteen
  · exact le_of_eq principalMinimum_223t10_eq_six
  · exact le_of_eq principalMinimum_223t11_eq_zero

theorem principalMinimum_223_eq_profile (t : ℕ) (ht : 1 ≤ t) :
    principalMinimum ([2,2,3] ++ [t]) = 12 * t - (t^2 + 14) := by
  refine principalMinimum_eq_profile_of_finite_upper [2,2,3] 14 ?_ (by decide)
    finiteUpper_223 t ht
  intro i
  fin_cases i <;> decide

theorem familyClaim_223 : familyClaim [2,2,3] 2 2 :=
  familyClaim_of_profile [2,2,3] 2 2 14 (by decide) (by decide)
    (fun _ ht hn => profile_support_two (by decide) (by decide) ht hn)
    principalMinimum_223_eq_profile

end PrincipalNullity
