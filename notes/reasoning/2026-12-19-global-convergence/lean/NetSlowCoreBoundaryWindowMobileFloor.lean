import NetSlowCoreBoundaryWindowMobileCharge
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
variable {q M : ℝ} {w : Six}

theorem lower_supply (d : Base k m E R q S v) (reg : regime k E R q) (hz : u ∈ S)
    (eq : carry k (velocity k m E R u) = 0) (high : E/20 ≤ carry k u)
    (top : ∀ z ∈ S, carry k z ≤ carry k u) : 8*u 3 ≤ E := by
  have hk := d.hk
  have n := d.core.nonneg _ hz
  have a := charge d hz eq high
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hz) 0
  let Q := q+k 6*(q/k 7)
  have fl : 4*Q ≤ k 5*u 4 := by
    apply (div_le_iff₀' (hk 5)).mp
    unfold regime at reg
    unfold Q
    linarith only [reg,margin d hz hz top,downstream d hz eq high,d.he]
  have p := div_pos (hk 7) (mul_pos (by norm_num : (0:ℝ)<10) (add_pos (hk 6) (hk 7)))
  have id : k 7/(10*(k 6+k 7))*Q = q/10 := by
    have h := hk 7
    have g := add_pos (hk 6) h
    unfold Q
    field_simp
    ring
  apply le_of_mul_le_mul_left _ d.pq
  linarith only [a,mul_nonneg (hk 4).le (n 2),mul_nonneg (hk 7).le (n 5),
    mul_le_mul_of_nonneg_left fl (mul_nonneg p.le (n 3)),congrArg (fun t => t*u 3) id,
    mul_le_mul_of_nonneg_right d.kin.phos (n 0),
    mul_le_mul_of_nonneg_left (show u 0 ≤ E by linarith only [te,n 1,n 2,n 3,n 5,n 7]) d.pq.le]

theorem core_floor (d : Base k m E R q S v) (reg : regime k E R q) (hu : u ∈ S) :
    k 5*E/10+4*(q+k 6*(q/k 7)) ≤ k 5*u 4 := by
  obtain ⟨z,hz,eq,top⟩ := carry_peak d hu
  have cap : carry k z ≤ 47/200*E := by
    rcases le_total (E/20) (carry k z) with hi|lo
    · linarith only [lower_supply d reg hz eq hi top,downstream d hz eq hi]
    linarith only [lo,d.he]
  unfold regime at reg
  have l : 4*(q+k 6*(q/k 7))/k 5 ≤ u 4-E/10 := by
    linarith only [margin d hu hz top,cap,d.core.nonneg _ hu 3,reg,d.he]
  linarith only [(div_le_iff₀ (d.hk 5)).mp l]

theorem ref_floor (d : Base k m E R q S v) (reg : regime k E R q) :
    9/20*(k 5*E)+4*(q+k 6*(q/k 7)) ≤ k 5*v 4 := by
  unfold regime at reg
  have l : 4*(q+k 6*(q/k 7))/k 5 ≤ v 4-9/20*E := by
    linarith only [spare d.kin d.hm d.ref,reg,Growth.Y_pos d.hk]
  linarith only [(div_le_iff₀ (d.hk 5)).mp l]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.core_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
