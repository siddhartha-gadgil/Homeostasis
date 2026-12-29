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
variable {q M ε θ ξ : ℝ} {w : Six}

theorem lower_supply (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (reg : regime k E R q ε ξ) (hz : u ∈ S)
    (eq : carry k ε (velocity k m E R u) = 0) (high : ε*E/20 ≤ carry k ε u)
    (top : ∀ z ∈ S, carry k ε z ≤ carry k ε u) : 8*u 3 ≤ ε*E := by
  have hk := d.hk
  have n := d.core.nonneg _ hz
  have a := charge d r hz eq high
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hz) 0
  let Q := q+k 6*(q/k 7)
  have fl : 4*(ξ*Q) ≤ k 5*u 4 := by
    apply (div_le_iff₀' (hk 5)).mp
    unfold regime at reg
    unfold Q
    linarith only [reg,margin d r hz hz top,downstream d r hz eq high,mul_pos r.pos d.he]
  have p := div_pos (hk 7) (mul_pos (by norm_num : (0:ℝ)<10) (add_pos (hk 6) (hk 7)))
  have id : k 7/(10*(k 6+k 7))*Q = q/10 := by
    have h := hk 7
    have g := add_pos (hk 6) h
    unfold Q
    field_simp
    ring
  have xp : 0 < ξ := r.xp
  have pp := mul_pos r.pos xp
  apply le_of_mul_le_mul_left _ (mul_pos pp d.pq)
  linarith only [a,mul_nonneg (hk 4).le (n 2),mul_nonneg (hk 7).le (n 5),
    mul_le_mul_of_nonneg_left fl (mul_nonneg (mul_pos r.pos p).le (n 3)),congrArg (fun t => ε*ξ*t*u 3) id,
    mul_le_mul_of_nonneg_right d.kin.phos (mul_nonneg (mul_pos pp r.pos).le (n 0)),
    mul_le_mul_of_nonneg_left (show u 0 ≤ E by linarith only [te,n 1,n 2,n 3,n 5,n 7]) (mul_pos (mul_pos pp d.pq) r.pos).le]

theorem carry_cap (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (reg : regime k E R q ε ξ) (hu : u ∈ S) :
    carry k ε u ≤ 47/200*ε*E := by
  obtain ⟨z,hz,eq,top⟩ := carry_peak (ε:=ε) d hu
  have cap : carry k ε z ≤ 47/200*ε*E := by
    rcases le_total (ε*E/20) (carry k ε z) with hi|lo
    · linarith only [lower_supply d r reg hz eq hi top,downstream d r hz eq hi]
    linarith only [lo,mul_pos r.pos d.he]
  exact (top _ hu).trans cap

theorem core_floor (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (reg : regime k E R q ε ξ) (hu : u ∈ S) :
    ε*(k 5*E)/10+4*(ξ*(q+k 6*(q/k 7))) ≤ k 5*u 4 := by
  obtain ⟨z,hz,_,top⟩ := carry_peak (ε:=ε) d hu
  have cap := carry_cap d r reg hz
  unfold regime at reg
  have l : 4*(ξ*(q+k 6*(q/k 7)))/k 5 ≤ u 4-ε*E/10 := by
    linarith only [margin d r hu hz top,cap,d.core.nonneg _ hu 3,reg,mul_pos r.pos d.he]
  linarith only [(div_le_iff₀ (d.hk 5)).mp l]

theorem ref_floor (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (reg : regime k E R q ε ξ) :
    9/20*(ε*(k 5*E))+4*(ξ*(q+k 6*(q/k 7))) ≤ k 5*v 4 := by
  unfold regime at reg
  have l : 4*(ξ*(q+k 6*(q/k 7)))/k 5 ≤ v 4-9/20*ε*E := by
    linarith only [spare_scaled d.kin d.hm d.ref r.pos (r.lim) r.tp r.sel r.transfer r.hydro,reg,mul_pos r.pos (Growth.Y_pos d.hk)]
  linarith only [(div_le_iff₀ (d.hk 5)).mp l]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.core_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
