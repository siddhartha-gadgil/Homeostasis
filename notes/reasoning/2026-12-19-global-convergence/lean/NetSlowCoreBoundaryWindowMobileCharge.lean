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
variable {q M : ℝ} {w : Six}

set_option maxHeartbeats 1400000 in
theorem carry_rate (hk : ∀ i, 0 < k i) (u : Species) :
    carry k (velocity k m E R u)+m*carry k u =
      2*ratio k*(k 0*u 0+m*E) - (1+2*ratio k)*k 4*u 2 -
      (9/10-2*ratio k)*k 7*u 5 - (k 7/(10*(k 6+k 7)))*k 5*u 3*u 4 := by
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
  linear_combination -2*u 1*a - 2*u 2*b + (u 5/10)*c

def regime (k : Nine.Rates) (E R q : ℝ) :=
  10/9*Growth.Y k + E/2 + 4*(q+k 6*(q/k 7))/k 5 ≤ R

set_option maxHeartbeats 1200000 in
theorem charge (d : Base k m E R q S v) (hz : u ∈ S)
    (eq : carry k (velocity k m E R u) = 0)
    (high : E/20 ≤ carry k u) :
    k 4*u 2+17/20*k 7*u 5+(k 7/(10*(k 6+k 7)))*k 5*u 3*u 4 ≤ k 4/20*u 0 := by
  have hk := d.hk
  have n := d.core.nonneg _ hz
  have a := carry_rate (m := m) (E := E) (R := R) hk u
  rw [eq] at a
  have cost : 2*ratio k*E ≤ carry k u := by
    linarith only [high,mul_le_mul_of_nonneg_right (Fast.ratio_le d.kin) d.he.le]
  linarith only [a,mul_le_mul_of_nonneg_left cost d.hm,
    mul_le_mul_of_nonneg_right (production d.kin).2 (n 0),
    mul_nonneg (Critical.coeff hk).1.le (mul_nonneg (hk 4).le (n 2)),
    mul_le_mul_of_nonneg_right (Fast.ratio_le d.kin) (mul_nonneg (hk 7).le (n 5))]

theorem downstream (d : Base k m E R q S v) (hz : u ∈ S)
    (eq : carry k (velocity k m E R u) = 0) (high : E/20 ≤ carry k u) :
    carry k u ≤ u 3+11/100*E := by
  have hk := d.hk
  have n := d.core.nonneg _ hz
  have a := charge d hz eq high
  have p := div_pos (hk 7) (mul_pos (by norm_num : (0:ℝ)<10) (add_pos (hk 6) (hk 7)))
  have b := mul_nonneg (mul_nonneg (mul_pos p (hk 5)).le (n 3)) (n 4)
  have c : u 2 ≤ u 0/20 := by
    apply le_of_mul_le_mul_left _ (hk 4)
    linarith only [a,b,mul_nonneg (hk 7).le (n 5)]
  have ff : 20*k 4 ≤ k 7 := by linarith only [d.kin.phos,d.kin.transfer]
  have l : 340*u 5 ≤ u 0 := by
    apply le_of_mul_le_mul_left _ (hk 4)
    linarith only [a,b,mul_nonneg (hk 4).le (n 2),mul_le_mul_of_nonneg_right ff (n 5)]
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (d.core.totals _ hz) 0
  linarith only [(carry_bounds d.kin n).2,te,c,l,n 0,n 1,n 2,n 3,n 5,n 7]

end Mobile
end Window
end Rim
#print axioms Rim.Window.Mobile.downstream
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
