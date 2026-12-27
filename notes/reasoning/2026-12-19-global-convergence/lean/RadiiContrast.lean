import RadiiCapture
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem contrast_peak (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (h : Area.Support k m E R S) (hp : Growth.PositiveSteady k m E R p)
    (le : k 0 ≤ k 3+k 4) {a X H : ℝ}
    (top : ∀ z ∈ S, a*stock (z-p) ≤ X)
    (high : ∀ z ∈ S, a*(z 7-p 7) ≤ H)
    (hx : x ∈ S) (e : a*stock (x-p) = X) (neg : a*(x 2-p 2) ≤ 0) :
    (m+k 0)*X ≤ k 0*H := by
  let f (v : Species) := a*(k 2*stock v-k 1*v 2)
  obtain ⟨z,hz,best,dz⟩ := h.peak f (by unfold f stock; fun_prop)
    (fun _ _ hd => ((((hasDerivAt_pi.mp hd 0).add (hasDerivAt_pi.mp hd 7)).const_mul
      (k 2)).sub ((hasDerivAt_pi.mp hd 2).const_mul (k 1))).const_mul a)
  have lower : k 2*X ≤ f (z-p) := by
    have b := best x hx
    unfold f at b ⊢
    unfold stock at b e ⊢
    simp only [Pi.sub_apply] at e ⊢
    linarith only [b,congrArg (fun t => k 2*t) e,mul_le_mul_of_nonneg_left neg (hk 1).le]
  have row (v : Species) : f (velocity k m E R v) =
      k 2*((k 3+k 4-k 0)*(a*stock v)+k 0*(a*v 7))-(m+k 3+k 4)*f v := by
    simp [f,stock,velocity,envz_field]
    ring
  have dp := row p
  rw [show velocity k m E R p = 0 from funext hp.2] at dp
  have dr := row z
  rw [dz] at dr
  have eq : (m+k 3+k 4)*f (z-p) =
      k 2*((k 3+k 4-k 0)*(a*stock (z-p))+k 0*(a*(z 7-p 7))) := by
    simp only [f,stock,Pi.sub_apply,Pi.zero_apply] at dp dr ⊢
    linarith only [dp,dr]
  apply le_of_mul_le_mul_left _ (hk 2)
  linarith only [eq,mul_le_mul_of_nonneg_left lower (add_pos (add_pos hm (hk 3)) (hk 4)).le,
    mul_le_mul_of_nonneg_left (top z hz) (mul_nonneg (hk 2).le (sub_nonneg.mpr le)),
    mul_le_mul_of_nonneg_left (high z hz) (mul_pos (hk 2) (hk 0)).le]

#print axioms contrast_peak
end
end GlobalEnvZ.Width.Radii
