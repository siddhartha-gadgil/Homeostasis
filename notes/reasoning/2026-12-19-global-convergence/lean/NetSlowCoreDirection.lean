import NetSlowCoreApprox
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

theorem dir_le {F : ℂ → ℝ} {d : ℂ} {a : ℝ} (hf : ContDiff ℝ 1 F)
    (h : ∀ z : ℂ, ∀ t : ℝ, 0 ≤ t → F (z+t • d) ≤ F z+a*t) (z : ℂ) :
    fderiv ℝ F z d ≤ a := by
  have der : HasDerivAt (fun t : ℝ => z+t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add z)
  have g := (hf.differentiable one_ne_zero z).hasFDerivAt
  have g' : HasFDerivAt F (fderiv ℝ F z) (z+(0:ℝ) • d) := by simpa using g
  have e := (g'.comp_hasDerivAt 0 der).sub ((hasDerivAt_id' (0:ℝ)).const_mul a)
  have p := e.nonpos_of_antitone (by
    intro x y xy
    change F (z+y • d)-a*y ≤ F (z+x • d)-a*x
    have u := h (z+x • d) (y-x) (sub_nonneg.mpr xy)
    rw [add_assoc,← add_smul,add_sub_cancel] at u
    linarith only [u])
  simpa using p

theorem slope_approx {X : Type*} [TopologicalSpace X] {S : Set X} {d : ℂ}
    {z : X → ℂ} {f : X → ℝ} {a : ℝ}
    (hs : IsCompact S) (ns : S.Nonempty) (hz : Continuous z) (hf : Continuous f)
    {r s : ℂ → ℝ} (hr : ContDiff ℝ 1 r) (ht : ContDiff ℝ 1 s)
    (ar : ∀ z : ℂ, ∀ t : ℝ, r (z+t • d) = r z+t)
    (at' : ∀ z : ℂ, ∀ t : ℝ, s (z+t • d) = s z)
    (ord : ∀ x ∈ S, ∀ y ∈ S, s (z x) = s (z y) → r (z x) ≤ r (z y) →
      f y-f x ≤ a*(r (z y)-r (z x)))
    {ε : ℝ} (pe : 0 < ε) :
    ∃ F : ℂ → ℝ, ContDiff ℝ 1 F ∧ (∀ u, fderiv ℝ F u d ≤ a) ∧
      ∀ x ∈ S, |F (z x)-f x| < ε := by
  have h : Continuous (fun x => f x-a*r (z x)) :=
    hf.sub (continuous_const.mul (hr.continuous.comp hz))
  obtain ⟨G,hG,fit⟩ := down_approx hs ns hz h (down_pair hr ht ar at' (by
    intro x hx y hy e l
    linarith only [ord x hx y hy e l])) pe
  have reg : ContDiff ℝ 1 (fun x => G x+a*r x) := hG.1.add (contDiff_const.mul hr)
  refine ⟨_,reg,dir_le reg ?_,?_⟩
  · intro w t ht
    rw [ar]
    linarith only [hG.2 w t ht]
  intro x hx
  rw [show G (z x)+a*r (z x)-f x = G (z x)-(f x-a*r (z x)) by ring]
  exact fit x hx

#print axioms slope_approx
end
end GlobalEnvZ.Crossing.Net.SlowCore
