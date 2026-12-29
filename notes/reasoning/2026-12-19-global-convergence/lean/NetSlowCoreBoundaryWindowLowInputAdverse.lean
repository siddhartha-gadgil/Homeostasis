import NetSlowCoreBoundaryWindowLowInputDirectedProduct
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
variable {ε U c : ℝ}

set_option maxHeartbeats 1300000 in
theorem adverse_bound (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (side : c = 1 ∨ c = -1) (dn : 0 ≤ d) (mn : 0 ≤ M)
    (fl : ∀ z ∈ S, c*(k 7*(z-v) 5) ≤ d*(m*E))
    (bd : ∀ z ∈ S, |z 6-v 6| ≤ M)
    (small : 8*v 7 ≤ v 0)
    (sm : 4*(d*(v 0+v 7)) ≤ v 0)
    (low : k 8*v 6*(d*(v 0+v 7)) ≤ k 8*v 0*M/8)
    (hu : u ∈ S) (hit : c*(u 6-v 6) = -M) (sgn : 0 ≤ c*(u 7-v 7)) :
    k 8*(c*(u 0*u 6-v 0*v 6)) ≤ 0 := by
  have nz : c ≠ 0 := by rcases side with rfl|rfl <;> norm_num
  obtain ⟨q,b,⟨z,hz,eq,e⟩,l,g,t⟩ := signed_pools hk hs hp hv nz fl
  have n : 0 ≤ q 0 := by simpa [six] using b v hv 0
  have w := directed_span hk hm hp dn n l g t
  have lim (r) (hr : r ∈ S) : c*(r 0-v 0)+c*(r 7-v 7) ≤ q 0+d*(v 0+v 7) := by
    have a := (b r hr 1).trans w
    simp [six] at a
    linarith only [a]
  have nd := mul_nonneg dn (add_pos (hp.1 0) (hp.1 7)).le
  have p := directed_product (hs.nonneg _ hz 6) (hp.1 0) nd sm side
    (show c*(z 0-v 0) ≤ d*(v 0+v 7) by linarith only [lim z hz,eq]) (bd z hz)
  have neg : c = -1 → 2*(q 0+d*(v 0+v 7)) ≤ v 0 := by
    intro hc
    rw [hc] at eq
    linarith only [eq,small,sm,hs.nonneg _ hz 7,hp.1 0]
  have r := adverse_product (hs.nonneg _ hu 6) (hp.1 0) mn (add_nonneg n nd) side
    (show c*(u 0-v 0) ≤ q 0+d*(v 0+v 7) by linarith only [lim u hu,sgn]) neg hit
  have h := hp.2 7
  simp [envz_field] at h
  have a : 8*(k 8*v 6) ≤ k 9+k 10+m := by
    apply le_of_mul_le_mul_right _ (hp.1 0)
    linarith only [h,mul_le_mul_of_nonneg_left small (add_pos (add_pos (hk 9) (hk 10)) hm).le]
  linarith only [mul_le_mul_of_nonneg_left p (hk 8).le,e,
    mul_le_mul_of_nonneg_right a n,mul_le_mul_of_nonneg_left r (hk 8).le,low,
    mul_nonneg (mul_pos (hk 8) (hp.1 0)).le mn]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.adverse_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
