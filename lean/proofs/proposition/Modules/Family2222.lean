import FamilyAssembly
import ExactCase2222t1
import ExactCase2222t2
import ExactCase2222t3
import ExactCase2222t4
import ExactCase2222t5
import ExactCase2222t6
import ExactCase2222t7
import ExactCase2222t8
import ExactCase2222t9
import ExactCase2222t10
import ExactCase2222t11
import ExactCase2222t12
import ExactCase2222t13
import ExactCase2222t14
import ExactCase2222t15

namespace PrincipalNullity

theorem finiteUpper_2222 : finiteUpper [2,2,2,2] 12 := by
  intro t ht hlt
  change t < 16 at hlt
  interval_cases t
  · exact le_of_eq principalMinimum_2222t1_eq_three
  · exact le_of_eq principalMinimum_2222t2_eq_sixteen
  · exact le_of_eq principalMinimum_2222t3_eq_twentyseven
  · exact le_of_eq principalMinimum_2222t4_eq_thirtysix
  · exact le_of_eq principalMinimum_2222t5_eq_fortythree
  · exact le_of_eq principalMinimum_2222t6_eq_fortyeight
  · exact le_of_eq principalMinimum_2222t7_eq_fiftyone
  · exact le_of_eq principalMinimum_2222t8_eq_fiftytwo
  · exact le_of_eq principalMinimum_2222t9_eq_fiftyone
  · exact le_of_eq principalMinimum_2222t10_eq_fortyeight
  · exact le_of_eq principalMinimum_2222t11_eq_fortythree
  · exact le_of_eq principalMinimum_2222t12_eq_thirtysix
  · exact le_of_eq principalMinimum_2222t13_eq_twentyseven
  · exact le_of_eq principalMinimum_2222t14_eq_sixteen
  · exact le_of_eq principalMinimum_2222t15_eq_three

theorem principalMinimum_2222_eq_profile (t : ℕ) (ht : 1 ≤ t) :
    principalMinimum ([2,2,2,2] ++ [t]) = 16 * t - (t^2 + 12) := by
  refine principalMinimum_eq_profile_of_finite_upper [2,2,2,2] 12 ?_ (by decide)
    finiteUpper_2222 t ht
  intro i
  fin_cases i <;> decide

theorem familyClaim_2222 : familyClaim [2,2,2,2] 1 1 :=
  familyClaim_of_profile [2,2,2,2] 1 1 12 (by decide) (by decide)
    (fun _ ht hn => profile_support_one ht hn)
    principalMinimum_2222_eq_profile

end PrincipalNullity
