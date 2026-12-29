import NetSlowCoreBoundaryWindowLowInputBridgeRates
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

theorem bridge_core (w : TransferWindow k E R H P T) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (bd : ∀ z ∈ S, mag5 (z-v) ≤ M) (mn : 0 ≤ M) :
    Rest k m E R P T (SlowCore.speed k E R*M) (M/H) (insert v S) v := by
  have h := core_with hs hp tp
  have b (z) (hz : z ∈ insert v S) : mag5 (z-v) ≤ M := by
    rcases hz with rfl|hz
    · simpa [mag5,SlowCore.size] using mn
    exact bd z hz
  obtain ⟨_,j,r⟩ := w.times hm mild
  obtain ⟨_,l,o,g⟩ := rest_gain w.toClock hp w.he hm.le j r
  have ph := one_pos.trans_le w.unit
  refine ⟨w.toClock,h,hp,mem_insert v S,mul_nonneg (speed_pos w.pos w.he w.hr).le mn,
    div_nonneg mn ph.le,?_,?_,?_,hm.le,l,o,g⟩
  · rw [le_div_iff₀ ph]
    linarith only [mul_le_mul_of_nonneg_right w.slow mn]
  · intro z hz
    rw [abs_mul,abs_of_pos (w.pos 7)]
    exact c_peak w.pos hm.le h hp tp b hz
  intro z hz
  have t := b z hz
  unfold mag5 SlowCore.size at t
  have f : (1/k 10)*M ≤ T*(M/H)/1000 := by
    have o := w.pos 10
    field_simp
    linarith only [mul_le_mul_of_nonneg_right w.fast mn]
  apply le_trans _ f
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr (w.pos 10)).le
  change |(z-v) 6| ≤ M
  linarith only [t,abs_nonneg ((z-v) 0),abs_nonneg ((z-v) 1),
    abs_nonneg ((z-v) 2),abs_nonneg ((z-v) 7)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.bridge_core
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
