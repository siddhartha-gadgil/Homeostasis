import NetSlowCoreBoundaryWideSquares
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
namespace Wide

def flux (C A D Y : ℝ) (v : Species) :=
  cost C A D Y (v 0) (v 2) (v 3) (v 5) (v 6) (v 7)

def slope (C A D Y : ℝ) (f v : Species) :=
  flux C A D Y f * quad metric v + quad metric f * flux C A D Y v

set_option maxHeartbeats 6000000 in
theorem flux_mix (C A D Y c a d y u : ℝ) (v : Species) :
    flux (C+u*(c-C)) (A+u*(a-A)) (D+u*(d-D)) (Y+u*(y-Y)) v =
    flux C A D Y v + u*(flux c a d y v-flux C A D Y v) := by
  unfold flux cost form
  ring

theorem slope_mix (C A D Y c a d y u : ℝ) (f v : Species) :
    slope (C+u*(c-C)) (A+u*(a-A)) (D+u*(d-D)) (Y+u*(y-Y)) f v =
    slope C A D Y f v + u*(slope c a d y f v-slope C A D Y f v) := by
  unfold slope
  rw [flux_mix,flux_mix]
  ring

theorem along {l r x : ℝ} (g : ℝ → ℝ) (p : l < r) (lo : l ≤ x) (hi : x ≤ r)
    (mix : ∀ u, g (l+u*(r-l)) = g l + u*(g r-g l))
    (h : ∀ i, i = l ∨ i = r → g i < 0) : g x < 0 := by
  let u := (x-l)/(r-l)
  have pu := sub_pos.mpr p
  have a : 0 ≤ u := div_nonneg (sub_nonneg.mpr lo) pu.le
  have b : u ≤ 1 := (div_le_one pu).mpr (by linarith)
  have e : l+u*(r-l) = x := by unfold u; rw [div_mul_cancel₀ _ pu.ne']; ring
  have f := mix u
  rw [e] at f
  rw [f]
  rcases le_total (g r) (g l) with j|j
  · linarith only [h l (.inl rfl),mul_nonpos_of_nonneg_of_nonpos a (sub_nonpos.mpr j)]
  · linarith only [h r (.inr rfl),mul_le_mul_of_nonneg_right b (sub_nonneg.mpr j)]

end Wide
end Rim
#print axioms Rim.Wide.slope_mix
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
