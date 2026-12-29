import NetSlowCoreBoundaryWindowMobileStationary
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Mobile
open Excess Loose
variable {q e M : ℝ} {w : Six}

theorem oriented {σ x t : ℝ} (hs : |σ| = 1) (h : |x| ≤ t) : σ*x ≤ t :=
  (le_abs_self _).trans (by rwa [abs_mul,hs,one_mul])

theorem apply_frame (d : Data k m E R q S v) (box : Bounds S v w M) (low : m ≤ q/5)
    (hu : u ∈ S) {δ σ A : ℝ} (hs : |σ| = 1)
    (dp : 0 ≤ δ) (cap : δ ≤ 21/20) (ap : 0 ≤ A)
    (pos : 0 < A+δ*k 8*u 0+m) (small : u 3 ≤ v 4 → A ≤ k 4) :
    Frame q M m δ A (k 8*u 0) (k 8*v 6) (k 9+k 10+m+k 8*v 6)
      (σ*coord (u-v) 0) (σ*coord (u-v) 1) (σ*coord (u-v) 2)
      (σ*(u 7-v 7)) (σ*coord (u-v) 4) := by
  have n := d.core.nonneg _ hu
  have tot : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals u hu) 0
  have r : u 3 ≤ v 4 := by linarith only [tot,d.he,d.room,n 0,n 1,n 2,n 5,n 7]
  have p := mul_pos (d.hk 8) (d.ref.hp.1 6)
  refine ⟨d.pq,box.pos,d.hm,low,dp,cap,ap,(small r).trans d.kin.choose_spec.phos,
    mul_nonneg (d.hk 8).le (n 0),by rwa [← mul_assoc δ],p.le,?_,?_,
    oriented hs (box.small hu (box.first.trans (by norm_num : (116/5:ℝ) ≤ 24))),oriented hs (box.small hu box.second),oriented hs (removal d box hu),?_⟩
  · have h : (q+m)/k 10 ≤ 3/50 := (div_le_iff₀ (d.hk 10)).mpr (by linarith [d.kin.choose_spec.hydro])
    linarith only [d.out,mul_le_mul_of_nonneg_left h (d.hk 9).le,
      d.kin.choose_spec.hydro,p,d.hk 9,d.hm,low,d.pq]
  · linarith only [p,d.hk 9,d.hm,d.kin.choose_spec.hydro]
  rw [abs_mul,hs,one_mul]
  exact box.small hu box.fifth
end Mobile

end Window
end Rim
#print axioms Rim.Window.Mobile.apply_frame
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
