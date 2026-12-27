import FlatBox
namespace GlobalEnvZ.Flat
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

theorem fixed_deriv (u : Support k m E R S) (f : Species → ℝ)
    (d : ∀ (z : ℝ → Species) (v : Species), HasDerivAt z v 0 →
      HasDerivAt (fun t => f (z t)) (f v) 0)
    (flat : ∀ a ∈ S, ∀ b ∈ S, f a = f b) (x : Species) (hx : x ∈ S) :
    f (velocity k m E R x) = 0 := by
  obtain ⟨z,hz,hd,hs⟩ := u.curve x hx
  have h : IsLocalMax (fun t => f (z t)) 0 := by
    filter_upwards [hs] with t ht
    exact (flat _ ht _ (hz.symm ▸ hx)).le
  exact h.hasDerivAt_eq_zero (d _ _ hd)

theorem estimates (u : Support k m E R S) (hk : ∀ i, 0 < k i)
    (hy : 0 ≤ y) (flat : ∀ x ∈ S, x 6 = y) (s : ℝ) :
    ∃ b : Box k m E y s, (∃ x ∈ S, b.z = s*Z x) ∧
      ∀ x ∈ S, s*x 0 ≤ b.a ∧ s*x 7 ≤ b.h ∧ s*Z x ≤ b.z ∧ s*W x ≤ b.w := by
  have out := fixed_deriv u (fun x => x 6) (fun _ _ d => hasDerivAt_pi.mp d 6)
    (fun a ha b hb => (flat a ha).trans (flat b hb).symm)
  obtain ⟨a,ha,ma,da⟩ := u.peak (fun x => s*x 0) (by fun_prop)
    (fun _ _ d => (hasDerivAt_pi.mp d 0).const_mul s)
  obtain ⟨h,hh,mh,dh⟩ := u.peak (fun x => s*x 7) (by fun_prop)
    (fun _ _ d => (hasDerivAt_pi.mp d 7).const_mul s)
  obtain ⟨z,hz,mz,dz⟩ := u.peak (fun x => s*Z x) (by unfold Z; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact ((f 0).add (f 1)).const_mul s)
  obtain ⟨w,hw,mw,dw⟩ := u.peak (fun x => s*W x) (by unfold W Z; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact (((f 0).add (f 1)).add (f 2)).const_mul s)
  refine ⟨⟨s*a 0,s*h 7,s*Z z,s*W w,?_,?_,?_,?_⟩,⟨z,hz,rfl⟩,
    fun x hx => ⟨ma x hx,mh x hx,mz x hx,mw x hx⟩⟩
  · have d := mul_le_mul_of_nonneg_left (mz a ha) (hk 1).le
    simp [Z,velocity,envz_field,-mul_eq_zero,flat a ha] at da d ⊢
    linarith only [da,d,mul_le_mul_of_nonneg_left (mh a ha) (add_pos (hk 9) (hk 10)).le]
  · simp [velocity,envz_field,-mul_eq_zero,flat h hh] at dh
    linarith only [dh,mul_le_mul_of_nonneg_left (ma h hh) (mul_nonneg (hk 8).le hy)]
  · have d := mw z hz
    have o := out z hz
    simp [W,Z,velocity,envz_field,-mul_eq_zero,flat z hz] at dz d o ⊢
    linarith only [dz,congrArg (fun q => s*q) o,mul_le_mul_of_nonneg_left d (hk 3).le,
      mul_le_mul_of_nonneg_left (ma z hz) (hk 2).le,mul_le_mul_of_nonneg_left (mh z hz) (hk 10).le]
  have d := mz w hw
  have o := out w hw
  simp [W,Z,velocity,envz_field,-mul_eq_zero,flat w hw] at dw d o ⊢
  linarith only [dw,congrArg (fun q => s*q) o,mul_le_mul_of_nonneg_left d (hk 4).le,
    mul_le_mul_of_nonneg_left (mh w hw) (hk 10).le]

end
end GlobalEnvZ.Flat
