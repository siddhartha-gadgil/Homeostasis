import NetSlowCoreVariation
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

theorem pooled_cap (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (n : ∀ i, 0 ≤ x i) (s : Scale k m A C H x) :
    k 8*|pooled k m x| ≤ (C+k 10*A+C*H)*k 7 := by
  have nt : 0 ≤ Cut.total x := add_nonneg (n 6) (n 7)
  have a : k 8*x 7 ≤ A*k 7 := by
    apply le_trans _ s.mass
    apply mul_le_mul_of_nonneg_left _ (hk 8).le
    unfold mobile
    linarith only [n 0,n 1,n 2]
  rw [← abs_of_pos (hk 8),← abs_mul]
  unfold pooled
  have v := mul_le_mul s.growth s.output (mul_nonneg (hk 8).le nt) (hm.trans s.growth)
  apply abs_le.mpr
  constructor <;> linarith only [v,mul_le_mul_of_nonneg_left a (hk 10).le,
    mul_le_mul_of_nonneg_left s.pool (hk 7).le,mul_nonneg (mul_pos (hk 8) (hk 7)).le (n 5),
    mul_nonneg (mul_pos (hk 8) (hk 10)).le (n 7),mul_nonneg (mul_nonneg (hk 8).le hm) nt]

theorem pooled_change (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (s : Scale k m A C H x) (l : size (x-p) ≤ K*k 7*distance x p) :
    |pooled k m x-pooled k m p| ≤ (1+k 10*K+C)*k 7*distance x p := by
  have a : |Cut.total x-Cut.total p| ≤ distance x p := le_add_of_nonneg_right (abs_nonneg _)
  have r : |x 5-p 5| ≤ distance x p := le_add_of_nonneg_left (abs_nonneg _)
  rw [show pooled k m x-pooled k m p =
    k 7*(x 5-p 5)-k 10*(x 7-p 7)-m*(Cut.total x-Cut.total p) by unfold pooled; ring]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_sub _ _) le_rfl).trans
  rw [abs_mul,abs_mul,abs_mul m,abs_of_pos (hk 7),abs_of_pos (hk 10),abs_of_nonneg hm]
  linarith only [mul_le_mul_of_nonneg_left r (hk 7).le,
    mul_le_mul_of_nonneg_left ((paired x p).2.trans l) (hk 10).le,
    mul_le_mul s.growth a (abs_nonneg _) (hm.trans s.growth)]

#print axioms pooled_cap
#print axioms pooled_change
end SlowCore
end
end GlobalEnvZ.Crossing.Net
