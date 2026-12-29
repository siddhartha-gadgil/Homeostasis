import NetSlowCoreBoundaryWindowLowInputWeightedTime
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


theorem weighted_rest (w : WeightedClock k E R P T H) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hv : v ∈ S) (ln : 0 ≤ L) (mp : 0 ≤ M) (slow : 1000*T*L*H ≤ M)
    (fl : ∀ z ∈ S, |k 7*(z-v) 5| ≤ L) : Rest k m E R P T L (M+R) S v := by
  have hk := w.pos
  have n := hp.1
  have tp := hs.totals _ hv
  obtain ⟨_,j,r⟩ := w.times hm mild
  obtain ⟨_,l,o,g⟩ := rest_gain w.toClock hp w.he hm.le j r
  have f : Rest k m E R P T L (M+R) S v := by
    refine ⟨w.toClock,hs,hp,hv,ln,add_nonneg mp w.hr.le,
      ?_,fl,?_,hm.le,l,o,g⟩
    · linarith only [slow,mul_le_mul_of_nonneg_left w.unit (mul_nonneg w.pt.le ln),w.hr]
    intro z hz
    have tr : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals _ hz) 1
    have tv : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    have nz := hs.nonneg _ hz
    have y : |z 6-v 6| ≤ M+R := by
      rw [abs_le]
      constructor <;> linarith only [mp,tr,tv,nz 4,nz 5,nz 6,nz 7,n 4,n 5,n 6,n 7]
    apply (mul_le_mul_of_nonneg_left y (one_div_pos.mpr (hk 10)).le).trans
    have t : 1000 ≤ k 10*T := w.exit.trans (mul_le_mul_of_nonneg_left w.bounds.1 (hk 10).le)
    have h := hk 10
    field_simp
    linarith only [mul_le_mul_of_nonneg_right t (add_nonneg mp w.hr.le)]
  exact f
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted_rest
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
