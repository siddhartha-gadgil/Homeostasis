import TotalBox
namespace GlobalEnvZ.Total
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

theorem output_zero (u : Support k m E R S) (flat : ∀ x ∈ S, output x = y) :
    ∀ x ∈ S, output (velocity k m E R x) = 0 :=
  Flat.fixed_deriv u output (fun _ _ d => (hasDerivAt_pi.mp d 6).add (hasDerivAt_pi.mp d 7))
    (fun a ha b hb => (flat a ha).trans (flat b hb).symm)

theorem estimates (u : Support k m E R S) (hk : ∀ i, 0 < k i)
    (flat : ∀ x ∈ S, output x = y) (hv : p ∈ S) (low : ∀ x ∈ S, p 7 ≤ x 7)
    (s : ℝ) (sign : s = 1 ∨ s = -1) :
    ∃ b : Box k m E y (k 8*p 6) s, (∃ x ∈ S, b.z = s*Z x) ∧
      ∀ x ∈ S, s*X x ≤ b.a ∧ s*x 7 ≤ b.h ∧ s*Z x ≤ b.z ∧ s*W x ≤ b.w := by
  have out := output_zero u flat
  obtain ⟨a,ha,ma,da⟩ := u.peak (fun x => s*X x) (by unfold X; fun_prop)
    (fun _ _ d => ((hasDerivAt_pi.mp d 0).add (hasDerivAt_pi.mp d 7)).const_mul s)
  obtain ⟨h,hh,mh,dh⟩ := u.peak (fun x => s*x 7) (by fun_prop)
    (fun _ _ d => (hasDerivAt_pi.mp d 7).const_mul s)
  obtain ⟨z,hz,mz,dz⟩ := u.peak (fun x => s*Z x) (by unfold Z X; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact (((f 0).add (f 7)).add (f 1)).const_mul s)
  obtain ⟨w,hw,mw,dw⟩ := u.peak (fun x => s*W x) (by unfold W Z X; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact ((((f 0).add (f 7)).add (f 1)).add (f 2)).const_mul s)
  refine ⟨⟨s*X a,s*h 7,s*Z z,s*W w,?_,?_,?_,?_⟩,⟨z,hz,rfl⟩,
    fun x hx => ⟨ma x hx,mh x hx,mz x hx,mw x hx⟩⟩
  · have d := mul_le_mul_of_nonneg_left (mz a ha) (hk 1).le
    simp [Z,X,velocity,envz_field,-mul_eq_zero] at da d ⊢
    linarith only [da,d,mul_le_mul_of_nonneg_left (mh a ha) (hk 0).le]
  · have cmp : s*h 6 ≤ s*p 6 := by
      have l := low h hh
      have f := flat h hh
      have g := flat p hv
      have j := mh p hv
      unfold output at f g
      rcases sign with rfl|rfl <;> linarith
    have b := mul_le_mul_of_nonneg_left cmp (mul_nonneg (hk 8).le (u.nn _ hh 0))
    have d := mul_le_mul_of_nonneg_left (ma h hh) (mul_nonneg (hk 8).le (u.nn _ hv 6))
    simp [X,velocity,envz_field,-mul_eq_zero] at dh d ⊢
    linarith only [dh,d,b]
  · have d := mw z hz
    have o := out z hz
    have e := flat z hz
    have j := mul_le_mul_of_nonneg_left (ma z hz) (hk 2).le
    simp [W,Z,X,output,velocity,envz_field,-mul_eq_zero] at dz d o e j ⊢
    linarith only [dz,congrArg (fun q => s*q) o,mul_le_mul_of_nonneg_left d (hk 3).le,
      j,mul_le_mul_of_nonneg_left (mh z hz) (hk 10).le,congrArg (fun q => s*m*q) e]
  have d := mz w hw
  have o := out w hw
  have e := flat w hw
  simp [W,Z,X,output,velocity,envz_field,-mul_eq_zero] at dw d o e ⊢
  linarith only [dw,congrArg (fun q => s*q) o,mul_le_mul_of_nonneg_left d (hk 4).le,
    mul_le_mul_of_nonneg_left (mh w hw) (hk 10).le,congrArg (fun q => s*m*q) e]

end
end GlobalEnvZ.Total
