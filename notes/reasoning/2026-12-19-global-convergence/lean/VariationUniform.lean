import VariationGain
import VariationApprox
open Set Metric
open scoped NNReal
namespace GlobalEnvZ.Variation

theorem compact_approx {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : ContDiff ℝ 2 f)
    {K : Set X} (hk : IsCompact K) {c : ℝ≥0} (hc : 0 < c) :
    ∃ r > (0:ℝ), ∀ p ∈ K, ApproximatesLinearOn f (fderiv ℝ f p) (closedBall p r) c := by
  let U := {u : X × X | ‖fderiv ℝ f (u.1+u.2) - fderiv ℝ f u.1‖ < c}
  have op : IsOpen U := by
    have con := hf.continuous_fderiv (by norm_num)
    exact isOpen_lt ((con.comp (continuous_fst.add continuous_snd)).sub
      (con.comp continuous_fst)).norm continuous_const
  have sub : K ×ˢ {(0:X)} ⊆ U := by
    rintro ⟨p,y⟩ ⟨_,hy⟩
    change y = 0 at hy
    simp [U,hy,hc]
  obtain ⟨_,V,_,ov,ku,zv,mul⟩ := generalized_tube_lemma hk isCompact_singleton op sub
  obtain ⟨r,hr,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (ov.mem_nhds (zv (mem_singleton (0:X))))
  refine ⟨r,hr,?_⟩
  intro p hp x hx y hy
  refine (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le'
    (fun u _ => hf.differentiable (by norm_num) u) ?_ hy hx
  intro u hu
  have b : u-p ∈ closedBall (0:X) r := by
    simpa [mem_closedBall,dist_eq_norm] using hu
  have e : (p,u-p) ∈ U := mul ⟨ku hp,ball b⟩
  change ‖fderiv ℝ f (p+(u-p)) - fderiv ℝ f p‖ < c at e
  simpa using e.le

#print axioms compact_approx
end GlobalEnvZ.Variation
