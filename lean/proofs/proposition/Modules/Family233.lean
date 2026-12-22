import FamilyAssembly
import ExactCase233t1
import ExactCase233t2
import ExactCase233t3
import ExactCase233t4
import ExactCase233t5
import ExactCase233t6
import ExactCase233t7
import ExactCase233t8
import ExactCase233t9
import ExactCase233t10
import ExactCase233t11
import ExactCase233t12
import ExactCase233t13
import ExactCase233t14
import ExactCase233t15
import ExactCase233t16
import ExactCase233t17

namespace PrincipalNullity

theorem finiteUpper_233 : finiteUpper [2,3,3] 19 := by
  intro t ht hlt
  change t < 18 at hlt
  interval_cases t
  · exact le_of_eq principalMinimum_233t1_eq_zero
  · exact le_of_eq principalMinimum_233t2_eq_thirteen
  · exact le_of_eq principalMinimum_233t3_eq_twentysix
  · exact le_of_eq principalMinimum_233t4_eq_thirtyseven
  · exact le_of_eq principalMinimum_233t5_eq_fortysix
  · exact le_of_eq principalMinimum_233t6_eq_fiftythree
  · exact le_of_eq principalMinimum_233t7_eq_fiftyeight
  · exact le_of_eq principalMinimum_233t8_eq_sixtyone
  · exact le_of_eq principalMinimum_233t9_eq_sixtytwo
  · exact le_of_eq principalMinimum_233t10_eq_sixtyone
  · exact le_of_eq principalMinimum_233t11_eq_fiftyeight
  · exact le_of_eq principalMinimum_233t12_eq_fiftythree
  · exact le_of_eq principalMinimum_233t13_eq_fortysix
  · exact le_of_eq principalMinimum_233t14_eq_thirtyseven
  · exact le_of_eq principalMinimum_233t15_eq_twentysix
  · exact le_of_eq principalMinimum_233t16_eq_thirteen
  · exact le_of_eq principalMinimum_233t17_eq_zero

theorem principalMinimum_233_eq_profile (t : ℕ) (ht : 1 ≤ t) :
    principalMinimum ([2,3,3] ++ [t]) = 18 * t - (t^2 + 19) := by
  refine principalMinimum_eq_profile_of_finite_upper [2,3,3] 19 ?_ (by decide)
    finiteUpper_233 t ht
  intro i
  fin_cases i <;> decide

theorem familyClaim_233 : familyClaim [2,3,3] 2 2 :=
  familyClaim_of_profile [2,3,3] 2 2 19 (by decide) (by decide)
    (fun _ ht hn => profile_support_two (by decide) (by decide) ht hn)
    principalMinimum_233_eq_profile

end PrincipalNullity
