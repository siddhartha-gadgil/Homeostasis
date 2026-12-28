import NetSlowCoreBoundaryLength
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def rate (J : Species →L[ℝ] Species) (v : Species) :=
  (∑ i, v i * J v i) / size v

theorem scaled_rate (J : Species →L[ℝ] Species) (v : Species) {c : ℝ} (hc : c ≠ 0) :
    rate J (c • v) = rate J v := by
  unfold rate size
  rw [map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,
    show ∀ a b : ℝ, c * a * (c * b) = c^2 * (a * b) by intros; ring,
    ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hc)

def growth (k : Nine.Rates) (m E R : ℝ) (S : Set Species) :
    C(sectionSet k m E R S,ℝ) where
  toFun u := rate (fderiv ℝ (velocity k m E R) u.val.1) u.val.2
  continuous_toFun := by
    have cj := (smooth_velocity k m E R).continuous_fderiv (by norm_num)
    refine Continuous.div (f := fun u : sectionSet k m E R S => ∑ i, u.val.2 i * fderiv ℝ (velocity k m E R) u.val.1 u.val.2 i) (g := fun u => ∑ i, u.val.2 i ^ 2) ?_ ?_ ?_
    · apply continuous_finsetSum; intro i _; fun_prop
    · apply continuous_finsetSum; intro i _; fun_prop
    intro u
    apply (size_pos ?_).ne'
    intro e
    have h := u.property.2.1
    rw [e,norm_zero] at h
    exact zero_ne_one h

end Rim
#print axioms Rim.growth
#print axioms Rim.scaled_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
