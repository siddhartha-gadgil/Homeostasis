import NetSlowCoreBoundaryWindowLowInputFluxPeak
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

set_option maxHeartbeats 1400000 in
theorem full_cross (w : Rest k m E R P T L U S v) (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M)
    (limit : ∀ z ∈ S, 820*T*k 7*k 5*R ≤ k 6+k 7+k 5*z 4)
    (hu : u ∈ S) : R*|mobile (u-v)| ≤ v 3*M/40 := by
  obtain ⟨x,hx,top⟩ := w.core.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous (fun z : Species => |(z-v) 5|) by fun_prop).continuousOn
  obtain ⟨z,hz,b,e⟩ := row_single w.core (funext w.hp.2) hx 5
  let C := |(z-v) 5|
  have cn : 0 ≤ C := abs_nonneg _
  have fl (y) (hy : y ∈ S) : |k 7*(y-v) 5| ≤ k 7*C := by
    rw [abs_mul,abs_of_pos (w.pos 7)]
    exact mul_le_mul_of_nonneg_left ((top hy).trans b) (w.pos 7).le
  have l : k 7*C ≤ L := by
    have t := w.flux _ hz
    rw [abs_mul,abs_of_pos (w.pos 7)] at t
    exact t
  have r : Rest k m E R P T (k 7*C) U S v :=
    ⟨w.toClock,w.core,w.hp,w.hv,mul_nonneg (w.pos 7).le cn,w.mn,
      by linarith only [w.slow,mul_le_mul_of_nonneg_left l w.pt.le],
      fl,w.out,w.hm,w.supply,w.occ,w.gain⟩
  have h := flux_peak w hm bd hz e
  have f : |mobile (z-v)| ≤ 20*T*(k 7*C) := full_sensor r he (by intro e; exact (hm.ne' e).elim) hz 3 (by decide)
  have g : |mobile (u-v)| ≤ 20*T*(k 7*C) := full_sensor r he (by intro e; exact (hm.ne' e).elim) hu 3 (by decide)
  have n := w.core.nonneg _ hz
  have tr : z 4+z 5+z 6+z 7 = R := congrFun (w.core.totals _ hz) 1
  have lo : z 4 ≤ R := by linarith only [tr,n 5,n 6,n 7]
  apply le_of_mul_le_mul_left _ (w.pos 5)
  change (k 6+k 7+k 5*z 4)*C ≤ _ at h
  linarith only [h,mul_le_mul_of_nonneg_right (limit z hz) cn,
    mul_le_mul_of_nonneg_left g (mul_pos (w.pos 5) hr).le,
    mul_le_mul_of_nonneg_left f (mul_nonneg (w.pos 5).le (n 4)),
    mul_le_mul_of_nonneg_right lo (mul_nonneg (mul_pos (mul_pos w.pt (w.pos 7)) (w.pos 5)).le cn)]

theorem flux_cross (w : Rest k m E R P T L U S v) (he : 0 < E) (hr : 0 < R) (hm : 0 < m)
    (_fac : Cut.factor k ≤ 3) (bd : ∀ z ∈ S, mag5 (z-v) ≤ M)
    (limit : ∀ z ∈ S, 820*T*k 7*k 5*R ≤ k 6+k 7+k 5*z 4)
    (hu : u ∈ S) : R*|mobile (u-v)| ≤ v 3*M/40 := by
  exact full_cross w he hr hm bd limit hu
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.flux_cross
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
