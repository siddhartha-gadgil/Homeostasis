import NetSlowCoreBoundaryOpen
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Sensor Critical

theorem lower_chain (hk : ∀ i, 0 < k i) {a z w h : ℝ}
    (adp : k 1*z+k 0*h ≤ (k 0+k 1)*a)
    (free : k 2*a+k 3*w+k 10*h ≤ (k 2+k 3)*z)
    (last : k 4*z+k 10*h ≤ k 4*w) :
    k 10*h ≤ k 0*ratio k*(a-h) := by
  have h₁ := hk 1
  have h₃ := hk 3
  have h₄ := hk 4
  have ha : k 1 * ratio k = k 2 * (1 - τ k) := by
    unfold ratio τ
    field_simp
    ring
  have ht : (k 3 + k 4) * τ k = k 3 := mul_div_cancel₀ _ (add_pos h₃ h₄).ne'
  obtain ⟨r,t,_,_⟩ := Critical.coeff hk
  have v : 0 < 1 - τ k := sub_pos.mpr ((div_lt_one (add_pos h₃ h₄)).mpr
    (lt_add_of_pos_right _ h₄))
  linarith only [mul_le_mul_of_nonneg_left adp r.le,mul_le_mul_of_nonneg_left free v.le,
    mul_le_mul_of_nonneg_left last t.le,congrArg (fun u => (z-a)*u) ha,
    congrArg (fun u => (z-w)*u) ht]

theorem pooled_bound (hk : ∀ i, 0 < k i) (u : Support k 0 E R S)
    {y : ℝ} (flat : ∀ x ∈ S, Total.output x = y) (x : Species) (hx : x ∈ S)
    (low : ∀ v ∈ S, x 7 ≤ v 7) : k 10*x 7 ≤ k 0*ratio k*x 0 := by
  obtain ⟨a,ha,ma,da⟩ := u.peak (fun v => -Total.X v) (by unfold Total.X; fun_prop)
    (fun _ _ d => ((hasDerivAt_pi.mp d 0).add (hasDerivAt_pi.mp d 7)).neg)
  obtain ⟨z,hz,mz,dz⟩ := u.peak (fun v => -Total.Z v) (by unfold Total.Z Total.X; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact (((f 0).add (f 7)).add (f 1)).neg)
  obtain ⟨w,hw,mw,dw⟩ := u.peak (fun v => -Total.W v) (by unfold Total.W Total.Z Total.X; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact ((((f 0).add (f 7)).add (f 1)).add (f 2)).neg)
  have out := Total.output_zero u flat
  refine le_trans (lower_chain hk (a := Total.X a) (z := Total.Z z) (w := Total.W w) ?_ ?_ ?_)
    (mul_le_mul_of_nonneg_left ?_ (mul_pos (hk 0) (Critical.coeff hk).1).le)
  · have d := mul_le_mul_of_nonneg_left (mz a ha) (hk 1).le
    simp [Total.Z,Total.X,velocity,envz_field] at da d ⊢
    linarith only [da,d,mul_le_mul_of_nonneg_left (low a ha) (hk 0).le]
  · have d := mul_le_mul_of_nonneg_left (mw z hz) (hk 3).le
    have j := mul_le_mul_of_nonneg_left (ma z hz) (hk 2).le
    have o := out z hz
    simp [Total.W,Total.Z,Total.X,Total.output,velocity,envz_field] at dz d o j ⊢
    linarith only [dz,d,o,j,mul_le_mul_of_nonneg_left (low z hz) (hk 10).le]
  · have d := mul_le_mul_of_nonneg_left (mz w hw) (hk 4).le
    have o := out w hw
    simp [Total.W,Total.Z,Total.X,Total.output,velocity,envz_field] at dw d o ⊢
    linarith only [dw,d,o,mul_le_mul_of_nonneg_left (low w hw) (hk 10).le]
  exact sub_le_iff_le_add.mpr (neg_le_neg_iff.mp (ma x hx))

#print axioms pooled_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
