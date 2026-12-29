import NetSlowCoreBoundaryWindowLowInputSignedStop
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

structure SignedClock (k : Nine.Rates) (E R P T : ℝ) : Prop extends Clock k P T where
  he : 0 < E
  hr : 0 < R
  load : input k ≤ k 1
  slow : 1000*T*SlowCore.speed k E R ≤ 1

theorem SignedClock.ratio_le (w : SignedClock k E R P T) : Sensor.ratio k ≤ 1 := by
  unfold Sensor.ratio
  rw [div_le_iff₀ (mul_pos (w.pos 1) (add_pos (w.pos 3) (w.pos 4)))]
  have h := w.load
  unfold input at h
  linarith only [(div_le_iff₀ (add_pos (w.pos 3) (w.pos 4))).mp h]

theorem SignedClock.times (w : SignedClock k E R P T)
    (hm : 0 < m) (mild : m ≤ 8*SlowCore.speed k E R) :
    1000*T*SlowCore.speed k E R ≤ 1 ∧ 100*m*T ≤ 1 ∧ 10*m ≤ k 0 := by
  have p := speed_pos w.pos w.he w.hr
  have t := mul_pos w.pt p
  have l := w.slow
  have h : 100*m*T ≤ 1 := by linarith only [l,mul_le_mul_of_nonneg_right mild w.pt.le,t]
  have ip : 0 < input k := div_pos (mul_pos (w.pos 2) (w.pos 4)) (add_pos (w.pos 3) (w.pos 4))
  have e : 1 ≤ k 0*P := by
    rw [w.adp]
    linarith only [mul_le_mul_of_nonneg_right w.load (one_div_pos.mpr ip).le,mul_one_div_cancel ip.ne']
  refine ⟨l,h,?_⟩
  apply le_of_mul_le_mul_right _ w.pp
  linarith only [h,e,mul_le_mul_of_nonneg_left w.bounds.1 hm.le,mul_pos hm w.pp]

theorem signed_small (w : SignedClock k E R P T) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (hp : Growth.PositiveSteady k m E R v) (tv : envzCons v = ![E,R]) :
    2*mobile v ≤ E := by
  obtain ⟨l,h,e⟩ := w.times hm mild
  have f := flux_stationary w.pos hm.le w.he
    (show v ∈ pool E R from ⟨fun i => (hp.1 i).le,tv⟩) (hp.2 5)
  have g := (rest_gain w.toClock hp w.he hm.le h e).1
  have t : 2*mobile v ≤ E := by
    linarith only [g,mul_le_mul_of_nonneg_left f w.pt.le,
      mul_le_mul_of_nonneg_right l w.he.le,mul_le_mul_of_nonneg_right h w.he.le,w.he]
  exact t
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.signed_small
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
