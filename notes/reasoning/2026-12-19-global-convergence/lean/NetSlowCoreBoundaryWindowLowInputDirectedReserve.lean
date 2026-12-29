import NetSlowCoreBoundaryWindowLowInputDirectedCollapse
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
variable {ε U c : ℝ}

theorem directed_reserve (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R v)
    (test : (9*m*k 1+supplyCost k m*(8*k 0+9*m))*SlowCore.speed k E R ≤
      m*k 1*(k 10+m)) : 8*v 7 ≤ v 0 := by
  have tv := Critical.equilibrium_totals hm _ hp.2
  have fl := flux_stationary hk hm.le he
    (show v ∈ pool E R from ⟨fun i => (hp.1 i).le,tv⟩) (hp.2 5)
  have a := hp.2 0
  have z := hp.2 1
  have t := hp.2 2
  have y := hp.2 6
  have h := hp.2 7
  simp [envz_field] at a z t y h
  have lim : (k 10+m)*v 7 ≤ SlowCore.speed k E R*E := by
    linarith only [fl,y,h,mul_pos hm (hp.1 6)]
  have pos := add_pos (add_pos (hk 3) (hk 4)) hm
  have eq : supplyCost k m*v 1 = m*v 1+(k 4+m)*v 2 := by
    unfold supplyCost
    rw [add_mul,div_mul_eq_mul_div,add_right_inj,div_eq_iff pos.ne']
    linear_combination (k 4+m)*t
  have lo : m*E ≤ m*v 0+m*v 7+supplyCost k m*v 1 := by
    rw [eq]
    linarith only [a,z,t,h,mul_pos (hk 7) (hp.1 5)]
  by_contra! bad
  have b : k 1*v 1 < (8*k 0+9*m)*v 7 := by
    linarith only [a,h,mul_lt_mul_of_pos_left bad (add_pos (hk 0) hm)]
  have p := supply_cost_pos hk hm.le
  have upper : m*k 1*E < (9*m*k 1+supplyCost k m*(8*k 0+9*m))*v 7 := by
    linarith only [mul_le_mul_of_nonneg_left lo (hk 1).le,
      mul_lt_mul_of_pos_left b p,mul_lt_mul_of_pos_left bad (mul_pos hm (hk 1))]
  have k0 := hk 0
  have k1 := hk 1
  linarith only [mul_lt_mul_of_pos_left upper (add_pos (hk 10) hm),
    mul_le_mul_of_nonneg_right test he.le,
    mul_le_mul_of_nonneg_left lim (show 0 ≤ 9*m*k 1+supplyCost k m*(8*k 0+9*m) by positivity)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.directed_reserve
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
