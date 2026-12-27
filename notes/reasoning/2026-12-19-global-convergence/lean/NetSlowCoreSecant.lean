import NetSlowCoreRemainder
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}
variable {B V β : ℝ}
variable {A K : ℝ}

theorem compare_plane {u c v s : ℝ} (small : s ≤ 1/2)
    (shift : |v-u| ≤ s*(|u|+|c|)) :
    |u|+|c| ≤ 2*(|v|+|c|) ∧ (0 ≤ v → -u ≤ |c|) := by
  have e : |v-u| ≤ 1/2*(|u|+|c|) :=
    shift.trans (mul_le_mul_of_nonneg_right small (by positivity))
  constructor
  · have z := abs_sub_le u v 0
    rw [sub_zero,sub_zero,abs_sub_comm u v] at z
    linarith only [z,e]
  intro pv
  by_cases h : 0 ≤ u
  · linarith only [h,abs_nonneg c]
  rw [abs_of_neg (lt_of_not_ge h)] at e
  linarith only [pv,e,le_abs_self (v-u)]

theorem v_row {u c v r j a y : ℝ} (hm : 0 ≤ m) (pj : 0 < j)
    (pa : 0 ≤ a) (py : 0 ≤ y) (pv : 0 ≤ v)
    (cmp : |u|+|c| ≤ 2*(|v|+|c|)) (lo : -u ≤ |c|)
    (err : |r| ≤ j/8*(|u|+|c|)) :
    j*c-m*v-a*u-y*c+r ≤ j/4*v+(2*j+a+y)*|c| := by
  rw [abs_of_nonneg pv] at cmp
  linarith only [mul_nonneg hm pv,mul_le_mul_of_nonneg_left cmp pj.le,
    le_abs_self r,err,mul_le_mul_of_nonneg_left lo pa,
    mul_le_mul_of_nonneg_left (le_abs_self c) pj.le,
    mul_le_mul_of_nonneg_left (neg_le_abs c) py,mul_nonneg pj.le (abs_nonneg c)]

theorem c_secant {u c v r j a y s : ℝ} (pj : 0 < j)
    (pa : j ≤ a) (py : 0 ≤ y) (pc : 0 ≤ c)
    (cmp : |u|+|c| ≤ 2*(|v|+|c|))
    (cost : 2*y*s ≤ 1/2)
    (err : r+a*c ≤ y*(|v|+s*j*(|u|+|c|))) (ps : 0 ≤ s) :
    r ≤ -(j/2)*c+(y+j/2)*|v| := by
  rw [abs_of_nonneg pc] at cmp err
  linarith only [err,mul_le_mul_of_nonneg_left cmp (mul_nonneg (mul_nonneg py ps) pj.le),
    mul_le_mul_of_nonneg_right cost (mul_nonneg pj.le (add_nonneg (abs_nonneg v) pc)),
    mul_le_mul_of_nonneg_right pa pc]

#print axioms compare_plane
#print axioms v_row
#print axioms c_secant
end SlowCore
end
end GlobalEnvZ.Crossing.Net
