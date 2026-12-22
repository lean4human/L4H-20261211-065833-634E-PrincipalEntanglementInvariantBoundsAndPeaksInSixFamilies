import FamilyAssembly
import ExactCase2223t1
import ExactCase2223t2
import ExactCase2223t3
import ExactCase2223t4
import ExactCase2223t5
import ExactCase2223t6
import ExactCase2223t7
import ExactCase2223t8
import ExactCase2223t9
import ExactCase2223t10
import ExactCase2223t11
import ExactCase2223t12
import ExactCase2223t13
import ExactCase2223t14
import ExactCase2223t15
import ExactCase2223t16
import ExactCase2223t17
import ExactCase2223t18
import ExactCase2223t19
import ExactCase2223t20
import ExactCase2223t21
import ExactCase2223t22
import ExactCase2223t23

namespace PrincipalNullity

theorem finiteUpper_2223 : finiteUpper [2,2,2,3] 17 := by
  intro t ht hlt
  change t < 24 at hlt
  interval_cases t
  · exact le_of_eq principalMinimum_2223t1_eq_6
  · exact le_of_eq principalMinimum_2223t2_eq_27
  · exact le_of_eq principalMinimum_2223t3_eq_46
  · exact le_of_eq principalMinimum_2223t4_eq_63
  · exact le_of_eq principalMinimum_2223t5_eq_78
  · exact le_of_eq principalMinimum_2223t6_eq_91
  · exact le_of_eq principalMinimum_2223t7_eq_102
  · exact le_of_eq principalMinimum_2223t8_eq_111
  · exact le_of_eq principalMinimum_2223t9_eq_118
  · exact le_of_eq principalMinimum_2223t10_eq_123
  · exact le_of_eq principalMinimum_2223t11_eq_126
  · exact le_of_eq principalMinimum_2223t12_eq_127
  · exact le_of_eq principalMinimum_2223t13_eq_126
  · exact le_of_eq principalMinimum_2223t14_eq_123
  · exact le_of_eq principalMinimum_2223t15_eq_118
  · exact le_of_eq principalMinimum_2223t16_eq_111
  · exact le_of_eq principalMinimum_2223t17_eq_102
  · exact le_of_eq principalMinimum_2223t18_eq_91
  · exact le_of_eq principalMinimum_2223t19_eq_78
  · exact le_of_eq principalMinimum_2223t20_eq_63
  · exact le_of_eq principalMinimum_2223t21_eq_46
  · exact le_of_eq principalMinimum_2223t22_eq_27
  · exact le_of_eq principalMinimum_2223t23_eq_6

theorem principalMinimum_2223_eq_profile (t : ℕ) (ht : 1 ≤ t) :
    principalMinimum ([2,2,2,3] ++ [t]) = 24 * t - (t^2 + 17) := by
  refine principalMinimum_eq_profile_of_finite_upper [2,2,2,3] 17 ?_ (by decide)
    finiteUpper_2223 t ht
  intro i
  fin_cases i <;> decide

theorem familyClaim_2223 : familyClaim [2,2,2,3] 1 1 :=
  familyClaim_of_profile [2,2,2,3] 1 1 17 (by decide) (by decide)
    (fun _ ht hn => profile_support_one ht hn)
    principalMinimum_2223_eq_profile

end PrincipalNullity
