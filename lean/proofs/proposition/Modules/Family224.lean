import FamilyAssembly
import ExactCase224t1
import ExactCase224t2_split
import ExactCase224t3_split
import ExactCase224t4
import ExactCase224t5
import ExactCase224t6
import ExactCase224t7
import ExactCase224t8
import ExactCase224t9
import ExactCase224t10
import ExactCase224t11
import ExactCase224t12
import ExactCase224t13
import ExactCase224t14
import ExactCase224t15

namespace PrincipalNullity

theorem finiteUpper_224 : finiteUpper [2,2,4] 21 := by
  intro t ht hlt
  change t < 16 at hlt
  interval_cases t
  · exact le_of_eq principalMinimum_224t1_eq_zero
  · exact le_of_eq principalMinimum_224t2_eq_seven
  · exact le_of_eq principalMinimum_224t3_eq_eighteen
  · exact le_of_eq principalMinimum_224t4_eq_twentyseven
  · exact le_of_eq principalMinimum_224t5_eq_thirtyfour
  · exact le_of_eq principalMinimum_224t6_eq_thirtynine
  · exact le_of_eq principalMinimum_224t7_eq_fortytwo
  · exact le_of_eq principalMinimum_224t8_eq_fortythree
  · exact le_of_eq principalMinimum_224t9_eq_fortytwo
  · exact le_of_eq principalMinimum_224t10_eq_thirtynine
  · exact le_of_eq principalMinimum_224t11_eq_thirtyfour
  · exact le_of_eq principalMinimum_224t12_eq_twentyseven
  · exact le_of_eq principalMinimum_224t13_eq_eighteen
  · exact le_of_eq principalMinimum_224t14_eq_seven
  · exact le_of_eq principalMinimum_224t15_eq_zero

theorem principalMinimum_224_eq_profile (t : ℕ) (ht : 1 ≤ t) :
    principalMinimum ([2,2,4] ++ [t]) = 16 * t - (t^2 + 21) := by
  refine principalMinimum_eq_profile_of_finite_upper [2,2,4] 21 ?_ (by decide)
    finiteUpper_224 t ht
  intro i
  fin_cases i <;> decide

theorem familyClaim_224 : familyClaim [2,2,4] 2 2 :=
  familyClaim_of_profile [2,2,4] 2 2 21 (by decide) (by decide)
    (fun _ ht hn => profile_support_two (by decide) (by decide) ht hn)
    principalMinimum_224_eq_profile

end PrincipalNullity
