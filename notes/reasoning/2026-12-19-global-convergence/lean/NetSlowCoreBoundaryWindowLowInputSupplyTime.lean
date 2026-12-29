import NetSlowCoreBoundaryWindowLowInputFreeTransfer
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


theorem supply_time_bound (w : Clock k P T) (hm : 0 < m) (hn : 0 < η)
    (slow : 1000*T*η ≤ 1) :
    1000*η ≤ k 10 ∧ 1000*η ≤ input k ∧
    supplyCost k m*η ≤ input k*η + m*input k/500 := by
  have d := add_pos (w.pos 3) (w.pos 4)
  have f := w.pos 4
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) f) d
  have lim (s : ℝ) (hs : 0 < s) (l : 1/s ≤ T) : 1000*η ≤ s := by
    have j : 1000*(1/s)*η ≤ 1 := by linarith only [slow,mul_le_mul_of_nonneg_right l hn.le]
    field_simp at j
    linarith only [j]
  have a := lim (input k) ip (by linarith only [w.total,w.pp,one_div_pos.mpr f])
  have b := lim (k 4) f (by linarith only [w.total,w.pp,one_div_pos.mpr ip])
  have c := lim (k 10) (w.pos 10) (by linarith only [w.bounds,w.pp])
  have t : k 4*supplyCost k m ≤ k 4*m+(k 4+m)*input k := by
    have q : feed k m ≤ input k := div_le_div_of_nonneg_left (mul_pos (w.pos 2) f).le d
      (by linarith only [hm])
    have h : k 4*supplyCost k m = k 4*m+(k 4+m)*feed k m := by
      unfold supplyCost feed
      ring
    rw [h]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left q (add_pos f hm).le)
  have j : supplyCost k m*η ≤ input k*η + m*input k/500 := by
    apply le_of_mul_le_mul_left _ f
    linarith only [mul_le_mul_of_nonneg_right t hn.le,
      mul_le_mul_of_nonneg_right a (mul_pos f hm).le,
      mul_le_mul_of_nonneg_right b (mul_pos hm ip).le]
  exact ⟨c,a,j⟩

theorem supply_time (w : Clock k P T) (hm : 0 < m) (hn : 0 < η)
    (slow : 1000*T*η ≤ 1) (high : 8*η ≤ m) :
    1000*η ≤ k 10 ∧ 1000*η ≤ input k ∧
    supplyCost k m*η ≤ input k*η + m*input k/500 ∧
    supplyCost k m*η ≤ m*input k := by
  obtain ⟨c,a,j⟩ := supply_time_bound w hm hn slow
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
  exact ⟨c,a,j,by linarith only [j,mul_le_mul_of_nonneg_right high ip.le,mul_pos hm ip]⟩
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.supply_time
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
