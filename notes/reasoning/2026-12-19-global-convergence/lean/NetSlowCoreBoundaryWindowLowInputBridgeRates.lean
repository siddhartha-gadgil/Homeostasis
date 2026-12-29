import NetSlowCoreBoundaryWindowLowInputFluxRoom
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

structure TransferWindow (k : Nine.Rates) (E R H P T : ℝ) : Prop extends Clock k P T where
  he : 0 < E
  hr : 0 < R
  unit : 1 ≤ H
  load : input k ≤ k 1
  fast : 1000*H ≤ k 10*T
  slow : 1000*T*SlowCore.speed k E R*H ≤ 1
  pool : 2*R*(k 6+k 7+k 5*R) ≤ H*E*(k 6+k 7) ∨ roomTest k E R T

theorem TransferWindow.ratio_le (w : TransferWindow k E R H P T) : Sensor.ratio k ≤ 1 := by
  unfold Sensor.ratio
  rw [div_le_iff₀ (mul_pos (w.pos 1) (add_pos (w.pos 3) (w.pos 4)))]
  have h := w.load
  unfold input at h
  linarith only [(div_le_iff₀ (add_pos (w.pos 3) (w.pos 4))).mp h]

theorem TransferWindow.times (w : TransferWindow k E R H P T)
    (hm : 0 < m) (mild : m ≤ 8*SlowCore.speed k E R) :
    1000*T*SlowCore.speed k E R ≤ 1 ∧ 100*m*T ≤ 1 ∧ 10*m ≤ k 0 := by
  have p := speed_pos w.pos w.he w.hr
  have t := mul_pos w.pt p
  have l : 1000*T*SlowCore.speed k E R ≤ 1 := by
    linarith only [w.slow,mul_le_mul_of_nonneg_left w.unit t.le]
  have h : 100*m*T ≤ 1 := by linarith only [l,mul_le_mul_of_nonneg_right mild w.pt.le,t]
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
  have e : 1 ≤ k 0*P := by
    rw [w.adp]
    linarith only [mul_le_mul_of_nonneg_right w.load (one_div_pos.mpr ip).le,mul_one_div_cancel ip.ne']
  refine ⟨l,h,?_⟩
  apply le_of_mul_le_mul_right _ w.pp
  linarith only [h,e,mul_le_mul_of_nonneg_left w.bounds.1 hm.le,mul_pos hm w.pp]

theorem bridge_rates (w : TransferWindow k E R H P T) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (hp : Growth.PositiveSteady k m E R v) (tv : envzCons v = ![E,R]) :
    2*mobile v ≤ E ∧ (R ≤ H*v 3 ∨ roomTest k E R T) := by
  obtain ⟨l,h,e⟩ := w.times hm mild
  have f := flux_stationary w.pos hm.le w.he
    (show v ∈ pool E R from ⟨fun i => (hp.1 i).le,tv⟩) (hp.2 5)
  have g := (rest_gain w.toClock hp w.he hm.le h e).1
  have t : 2*mobile v ≤ E := by
    linarith only [g,mul_le_mul_of_nonneg_left f w.pt.le,
      mul_le_mul_of_nonneg_right l w.he.le,mul_le_mul_of_nonneg_right h w.he.le,w.he]
  refine ⟨t,?_⟩
  rcases w.pool with pool|room
  swap
  · exact .inr room
  left
  have te : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tv 0
  have tr : v 4+v 5+v 6+v 7 = R := congrFun tv 1
  have n := hp.1
  have b := hp.2 5
  simp [envz_field] at b
  have r : v 4 ≤ R := by linarith only [tr,n 5,n 6,n 7]
  have q := add_pos (w.pos 6) (w.pos 7)
  have a : E*(k 6+k 7) ≤ 2*v 3*(k 6+k 7+k 5*R) := by
    unfold mobile at t
    linarith only [b,mul_le_mul_of_nonneg_left r (mul_pos (w.pos 5) (n 3)).le,
      mul_pos hm (n 5),mul_le_mul_of_nonneg_right (show E ≤ 2*(v 3+v 5) by linarith only [te,t]) q.le]
  apply le_of_mul_le_mul_right _ (add_pos q (mul_pos (w.pos 5) w.hr))
  linarith only [pool,mul_le_mul_of_nonneg_left a (zero_le_one.trans w.unit)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.bridge_rates
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
