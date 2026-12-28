import NetSlowCoreBoundaryMixFirst
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Mixed
variable {α y : ℝ}

theorem peak (hk : ∀ i, 0 < k i) (ha : 0 ≤ α) (hb : α ≤ 1)
    (u : Support k m E R S) (flat : ∀ x ∈ S, read α x = y) (s : ℝ) :
    ∃ (b : Bound k m E α y s) (h : Species), h ∈ S ∧ b.h = s*h 7 ∧
      (∀ x ∈ S, s*x 7 ≤ b.h) ∧ s*X α h ≤ b.a ∧ s*velocity k m E R h 7 = 0 := by
  have out := Flat.fixed_deriv u (read α)
    (fun _ _ d => (hasDerivAt_pi.mp d 6).add ((hasDerivAt_pi.mp d 7).const_mul α))
    (fun a ha b hb => (flat a ha).trans (flat b hb).symm)
  obtain ⟨h,sh,mh,dh⟩ := u.peak (fun x => s*x 7) (by fun_prop)
    (fun _ _ d => (hasDerivAt_pi.mp d 7).const_mul s)
  obtain ⟨a,sa,ma,da⟩ := u.peak (fun x => s*X α x) (by unfold X; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact ((f 0).add ((f 7).const_mul α)).const_mul s)
  obtain ⟨z,sz,mz,dz⟩ := u.peak (fun x => s*Z α x) (by unfold Z X; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact (((f 0).add ((f 7).const_mul α)).add (f 1)).const_mul s)
  obtain ⟨w,sw,mw,dw⟩ := u.peak (fun x => s*W α x) (by unfold W Z X; fun_prop) (by
    intro _ _ d
    have f := hasDerivAt_pi.mp d
    exact ((((f 0).add ((f 7).const_mul α)).add (f 1)).add (f 2)).const_mul s)
  refine ⟨⟨s*X α a,s*Z α z,s*W α w,s*h 7,
    first hk ha hb u flat sa sh (ma h sh) (mh a sa) (mz a sa) da dh,?_,?_⟩,
    h,sh,rfl,mh,ma h sh,dh⟩
  · have d := mul_le_mul_of_nonneg_left (mw z sz) (hk 3).le
    have o := out z sz
    have e := flat z sz
    have j := mul_le_mul_of_nonneg_left (ma z sz) (hk 2).le
    simp [W,Z,X,read,velocity,envz_field,-mul_eq_zero] at dz d o e j ⊢
    linarith only [dz,congrArg (fun q => s*q) o,d,j,
      mul_le_mul_of_nonneg_left (mh z sz) (hk 10).le,congrArg (fun q => s*m*q) e]
  have d := mul_le_mul_of_nonneg_left (mz w sw) (hk 4).le
  have o := out w sw
  have e := flat w sw
  simp [W,Z,X,read,velocity,envz_field,-mul_eq_zero] at dw d o e ⊢
  linarith only [dw,congrArg (fun q => s*q) o,d,
    mul_le_mul_of_nonneg_left (mh w sw) (hk 10).le,congrArg (fun q => s*m*q) e]

end Mixed
#print axioms Mixed.peak
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
