import NetSlowCoreRest
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}

variable {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → ℂ} {x : ℝ → X} {y : X} {K M : ℝ}

theorem repeats_end (h : MapClusterPt p atBot γ ∨ MapClusterPt p atTop γ) : Repeats γ p := by
  intro r pr T
  rcases h with h|h
  · have w := frequently_atBot.mp (h.frequently (Metric.ball_mem_nhds p pr))
    obtain ⟨t,_,ht⟩ := w 0
    obtain ⟨s,l,hs⟩ := w (t-T)
    exact ⟨s,t,by linarith,(Metric.mem_ball.mp hs).le,(Metric.mem_ball.mp ht).le⟩
  have w := frequently_atTop.mp (h.frequently (Metric.ball_mem_nhds p pr))
  obtain ⟨s,_,hs⟩ := w 0
  obtain ⟨t,l,ht⟩ := w (s+T)
  exact ⟨s,t,l,(Metric.mem_ball.mp hs).le,(Metric.mem_ball.mp ht).le⟩

theorem no_injective (hs : IsCompact S) (hz : Continuous z) (emb : InjOn z S)
    (xs : ∀ t, x t ∈ S) (eq : γ = z ∘ x)
    (cg : ContDiff ℝ 1 γ) (inj : Function.Injective γ)
    (pk : 0 < K) (energy : Budget γ K)
    {f g : X → ℝ} (cf : Continuous f) (ch : Continuous g)
    (dx : ∀ t, (deriv γ t).re = f (x t)) (dy : ∀ t, (deriv γ t).im = g (x t))
    (uniq : ∀ w ∈ S, ∀ u ∈ S, f w = 0 → g w = 0 → f u = 0 → g u = 0 → w = u) : False := by
  have diff := cg.differentiable one_ne_zero
  let V := fun w => (f w : ℂ) + (g w : ℂ)*Complex.I
  have cv : Continuous V := by unfold V; fun_prop
  obtain ⟨w,_,mw⟩ := hs.exists_isMaxOn ⟨x 0,xs 0⟩ cv.norm.continuousOn
  let L := ‖V w‖+1
  have pl : 0 < L := by unfold L; positivity
  have bd (t : ℝ) : ‖deriv γ t‖ ≤ L := by
    have e : deriv γ t = V (x t) := by unfold V; rw [← dx,← dy,Complex.re_add_im]
    rw [e]
    exact (show ‖V (x t)‖ ≤ ‖V w‖ from mw (xs t)).trans (le_add_of_nonneg_right zero_le_one)
  have speed (i j : ℝ) (l : i ≤ j) : dist (γ j) (γ i) ≤ L*(j-i) := by
    rw [dist_eq_norm,← Real.norm_of_nonneg (sub_nonneg.mpr l)]
    exact Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => diff t)
      (fun t _ => bd t) convex_univ (mem_univ _) (mem_univ _)
  have rest (u : X) (hu : u ∈ S) (rep : Repeats γ (z u)) : f u = 0 ∧ g u = 0 := by
    constructor
    · apply rest_zero hs hz emb hu xs eq cg inj pl speed pk energy rep
        (q := fun t => (γ t).re-(z u).re) cf
      · intro t
        rw [← dx]
        exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (diff t).hasDerivAt).sub_const _
      · intro t
        rw [dist_eq_norm,← Complex.sub_re]
        exact Complex.abs_re_le_norm _
      intro t
      rw [← dx]
      exact le_add_of_nonneg_right (sq_nonneg _)
    apply rest_zero hs hz emb hu xs eq cg inj pl speed pk energy rep
      (q := fun t => (γ t).im-(z u).im) ch
    · intro t
      rw [← dy]
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (diff t).hasDerivAt).sub_const _
    · intro t
      rw [dist_eq_norm,← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    intro t
    rw [← dy]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have lim (F : Filter ℝ) [F.NeBot] : ∃ y ∈ S, MapClusterPt (z y) F γ := by
    obtain ⟨u,hu,h⟩ := hs.exists_clusterPt (f := map x F)
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall xs)))
    rw [eq]
    exact ⟨u,hu,MapClusterPt.continuousAt_comp hz.continuousAt h⟩
  obtain ⟨u,hu,l⟩ := lim atBot
  obtain ⟨v,hv,h⟩ := lim atTop
  obtain ⟨fu,gu⟩ := rest u hu (repeats_end (Or.inl l))
  obtain ⟨fv,gv⟩ := rest v hv (repeats_end (Or.inr h))
  obtain rfl := uniq u hu v hv fu gu fv gv
  apply two_ends cg inj pk energy l h
  intro t ne
  unfold action
  rw [dx,dy]
  by_contra! bad
  have e := uniq (x t) (xs t) u hu (by nlinarith [sq_nonneg (g (x t))])
    (by nlinarith [sq_nonneg (f (x t))]) fu gu
  exact ne (by rw [eq,Function.comp_apply,e])

#print axioms no_injective
end
end GlobalEnvZ.Crossing.Net.SlowCore
