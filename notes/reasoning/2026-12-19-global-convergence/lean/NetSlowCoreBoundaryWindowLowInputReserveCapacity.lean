import NetSlowCoreBoundaryWindowLowInputMidpointGlobal
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c T P : ℝ}


def reserveTime (k : Nine.Rates) :=
  holdTime k + max (4*(holdTime k+1/k 10)) (16*(1/k 10))

theorem reserve_time_le (hk : ∀ i, 0 < k i) :
    reserveTime k ≤ holdTime k*occupancyScale k := by
  have w := residence_read hk
  let H := max 8 (16/(holdTime k*k 10))
  have a : 8*holdTime k ≤ H*holdTime k :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) w.pp.le
  have h : 16 ≤ H*(holdTime k*k 10) :=
    (div_le_iff₀ (mul_pos w.pp (hk 10))).mp (le_max_right _ _)
  have b : 16*(1/k 10) ≤ H*holdTime k := by
    apply le_of_mul_le_mul_right _ (hk 10)
    linarith only [h,one_div_mul_cancel (hk 10).ne']
  change holdTime k+max _ _ ≤ holdTime k*(2+H)
  rw [← le_sub_iff_add_le']
  exact max_le (by linarith only [w.pp,a,b]) (by linarith only [w.pp,b])

theorem capacity_speed_envz (hk : ∀ i, 0 < k i) (he : 0 < E) :
    SlowCore.capacity k E R ≤ SlowCore.speed k E R*E := by
  unfold SlowCore.speed SlowCore.capacity
  rw [min_mul_of_nonneg _ _ he.le]
  apply min_le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 7).le)
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (add_pos (hk 6) (hk 7)).le
  linarith only [mul_pos (mul_pos (hk 5) (hk 7)) (mul_pos he he)]

theorem reserve_capacity_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (slow : 100*magnify k*(transit k+1/k 10)*occupancyScale k*SlowCore.speed k E R ≤ 1)
    (small : 16*magnify k*k 8*reserveTime k*SlowCore.capacity k E R ≤ k 9+k 10) :
    Cut.ClassGlobal k m E R := by
  have w := residence_read hk
  apply midpoint_either w hm he hr hy (le_max_left 8 (16/(holdTime k*k 10))) _ slow (.inr small)
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos w.pp (hk 10))).mp (le_max_right _ _)

theorem regulator_capacity_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hy : m = 0 → Growth.Y k < R)
    (slow : 100*magnify k*(transit k+1/k 10)*occupancyScale k*k 7 ≤ 1)
    (small : 16*magnify k*k 8*reserveTime k*(k 7*R) ≤ k 9+k 10) :
    Cut.ClassGlobal k m E R := by
  have w := residence_read hk
  have gp := one_pos.trans_le (magnify_one hk)
  have op := one_div_pos.mpr (hk 10)
  have rt : 0 < reserveTime k := add_pos w.pp
    (lt_of_lt_of_le (mul_pos (by norm_num) (add_pos w.pp op)) (le_max_left _ _))
  have os : 0 < occupancyScale k :=
    add_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) (le_max_left _ _))
  apply reserve_capacity_global hk he hr hm hy
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (mul_pos (mul_pos (mul_pos (by norm_num) gp) (add_pos w.pt op)) os).le).trans slow
  have h : SlowCore.capacity k E R ≤ k 7*R := (min_le_left _ _).trans
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (hk 7).le)
  exact (mul_le_mul_of_nonneg_left h (mul_pos (mul_pos (mul_pos (by norm_num) gp) (hk 8)) rt).le).trans small
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.reserve_capacity_global
#print axioms Rim.Window.LowInput.regulator_capacity_global
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
