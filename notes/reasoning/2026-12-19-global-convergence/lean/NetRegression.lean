import NetFailure
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory
variable {μ : Measure (pool E R)}

def Stationary (k : Nine.Rates) (m : ℝ) (μ : Measure (pool E R)) :=
  ∀ F : Species → ℝ, ContDiff ℝ 1 F → ∫ x, rate k m E R F x.val ∂μ = 0

theorem orthogonal (st : Stationary k m μ) {f : ℝ → ℝ} (cf : Continuous f) :
    ∫ x, f (V x.val)*speed k m x.val ∂μ = 0 := by
  let G := fun b => ∫ s in (0:ℝ)..b, f s
  have d (r : ℝ) : HasDerivAt G (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 r)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have cg : ContDiff ℝ 1 G := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun t => (d t).differentiableAt, (show deriv G = f from funext fun t =>
      (d t).deriv).symm ▸ cf⟩
  have cv : ContDiff ℝ 1 V := by unfold V; fun_prop
  have eq (x : Species) : rate k m E R (G ∘ V) x = f (V x)*speed k m x := by
    unfold rate
    rw [fderiv_comp x (d (V x)).differentiableAt (cv.differentiable (by norm_num) x),
      (d (V x)).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
    have hv : fderiv ℝ V x (velocity k m E R x) = speed k m x := by
      rw [speed,← pooled k m E R]
      unfold V
      let L : Species →L[ℝ] ℝ := (ContinuousLinearMap.proj (6 : Fin 8) : Species →L[ℝ] ℝ) + (ContinuousLinearMap.proj (7 : Fin 8) : Species →L[ℝ] ℝ)
      exact DFunLike.congr_fun (L.hasFDerivAt (x := x)).fderiv _
    rw [hv]
    simp [mul_comm]
  simp_rw [← eq]
  exact st _ (cg.comp cv)

#print axioms orthogonal
end
end GlobalEnvZ.Crossing.Net
