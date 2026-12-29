import NetSlowCoreBoundaryWindowMobileCarry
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

set_option maxHeartbeats 1400000 in
theorem carry_rate (hk : ∀ i, 0 < k i) (u : Species) :
    carry k ε (velocity k m E R u)+m*carry k ε u =
      2*ratio k*(k 0*u 0+m*E) - (1+2*ratio k)*k 4*u 2 -
      (1-ε/10-2*ratio k)*k 7*u 5 - ε*(k 7/(10*(k 6+k 7)))*k 5*u 3*u 4 := by
  have a : k 1*ratio k = k 2*(1-τ k) := by
    have p := hk 1
    have q := hk 3
    have r := hk 4
    unfold ratio τ
    field_simp
    ring
  have b : (1-τ k)*(k 3+k 4) = k 4 := by
    have p := hk 3
    have r := hk 4
    unfold τ
    field_simp
    ring
  have c := div_mul_cancel₀ (k 7) (mul_pos (by norm_num : (0:ℝ)<10) (add_pos (hk 6) (hk 7))).ne'
  simp [carry,velocity,envz_field]
  linear_combination -2*u 1*a - 2*u 2*b + (ε*u 5/10)*c

def regime (k : Nine.Rates) (E R q ε ξ : ℝ) :=
  (1+ε/9)*Growth.Y k + ε*E/2 + 4*(ξ*(q+k 6*(q/k 7)))/k 5 ≤ R

set_option maxHeartbeats 1200000 in
theorem charge (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (hz : u ∈ S)
    (eq : carry k ε (velocity k m E R u) = 0)
    (high : ε*E/20 ≤ carry k ε u) :
    k 4*u 2+17/20*k 7*u 5+ε*(k 7/(10*(k 6+k 7)))*k 5*u 3*u 4 ≤ ε*ξ*ε*k 4/20*u 0 := by
  have hk := d.hk
  have n := d.core.nonneg _ hz
  have a := carry_rate (ε := ε) (m := m) (E := E) (R := R) hk u
  rw [eq] at a
  have cost : 2*ratio k*E ≤ carry k ε u := by
    linarith only [high,mul_le_mul_of_nonneg_right (r.lim) d.he.le]
  linarith only [a,mul_le_mul_of_nonneg_left cost d.hm,
    mul_le_mul_of_nonneg_right (production d.kin r).2 (n 0),
    mul_nonneg (Critical.coeff hk).1.le (mul_nonneg (hk 4).le (n 2)),
    mul_le_mul_of_nonneg_right r.one (mul_nonneg (hk 7).le (n 5)),mul_le_mul_of_nonneg_right (MobileRates.ratio_le d.kin) (mul_nonneg (hk 7).le (n 5))]

theorem downstream (d : Base k m E R q S v) (r : Scale k q ε θ ξ) (hz : u ∈ S)
    (eq : carry k ε (velocity k m E R u) = 0) (high : ε*E/20 ≤ carry k ε u) :
    carry k ε u ≤ u 3+11/100*ε*E := by
  have hk := d.hk
  have n := d.core.nonneg _ hz
  have a := (charge d r hz eq high).trans (show ε*ξ*ε*k 4/20*u 0 ≤ ε*k 4/20*u 0 by
    linarith only [mul_le_mul_of_nonneg_right r.upper (mul_nonneg (mul_pos r.pos (hk 4)).le (n 0))])
  have p := div_pos (hk 7) (mul_pos (by norm_num : (0:ℝ)<10) (add_pos (hk 6) (hk 7)))
  have b := mul_nonneg (mul_nonneg (mul_pos (mul_pos r.pos p) (hk 5)).le (n 3)) (n 4)
  have c : u 2 ≤ ε*u 0/20 := by
    apply le_of_mul_le_mul_left _ (hk 4)
    linarith only [a,b,mul_nonneg (hk 7).le (n 5)]
  have ff : 20*k 4 ≤ k 7 := by linarith only [d.kin.phos,d.kin.transfer]
  have l : 340*u 5 ≤ ε*u 0 := by
    apply le_of_mul_le_mul_left _ (hk 4)
    linarith only [a,b,mul_nonneg (hk 4).le (n 2),mul_le_mul_of_nonneg_right ff (n 5)]
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hz) 0
  linarith only [(carry_bounds d.kin r n).2,c,l,mul_nonneg r.pos.le (n 0),mul_nonneg r.pos.le (n 1),
    mul_le_mul_of_nonneg_left (show u 0+u 1 ≤ E by linarith [n 2,n 3,n 5,n 7]) r.pos.le]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.downstream
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
