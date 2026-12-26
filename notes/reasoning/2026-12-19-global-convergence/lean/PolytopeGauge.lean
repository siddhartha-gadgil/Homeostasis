import PolytopeSecant
import Mathlib.Analysis.Calculus.MeanValue

/-! # The polyhedral gauge and its evolution on a differentiable path -/

namespace GlobalEnvZ.Ball
open Set Filter Topology
open scoped Pointwise
noncomputable section

theorem cv : Convex ℝ K := convex_convexHull ℝ _

theorem compact : IsCompact K := by
  apply Set.Finite.isCompact_convexHull
  let f := fun i : Fin 32 => lift (vertex i.val)
  apply ((finite_range f).union (finite_range (fun i => -f i))).subset
  rintro _ ⟨n,rfl⟩
  obtain ⟨j,hj,h|h⟩ := opposite n
  · exact .inl ⟨⟨j,hj⟩,h.symm⟩
  · exact .inr ⟨⟨j,hj⟩,h.symm⟩

theorem origin : (0 : X) ∈ K := by
  have h := cv (mem 0) (symmetric (mem 0)) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa using h

private theorem axes (i : Fin 6) : ∃ a : ℝ, 6 ≤ a ∧ Pi.single i (-a) ∈ K := by
  have aux (a : ℝ) (n : ℕ) (ha : 6 ≤ a) (he : Pi.single i (-a) = lift (vertex n)) :
      ∃ a : ℝ, 6 ≤ a ∧ Pi.single i (-a) ∈ K := ⟨a,ha,he.symm ▸ mem n⟩
  fin_cases i
  · apply aux 40 10 (by norm_num)
    ext j; fin_cases j <;> norm_num [Pi.single_apply,vertex,lift,column]
  · apply aux 60 16 (by norm_num)
    ext j; fin_cases j <;> norm_num [Pi.single_apply,vertex,lift,column]
  · apply aux 120 26 (by norm_num)
    ext j; fin_cases j <;> norm_num [Pi.single_apply,vertex,lift,column]
  · apply aux 30 28 (by norm_num)
    ext j; fin_cases j <;> norm_num [Pi.single_apply,vertex,lift,column]
  · apply aux 60 30 (by norm_num)
    ext j; fin_cases j <;> norm_num [Pi.single_apply,vertex,lift,column]
  · apply aux 60 31 (by norm_num)
    ext j; fin_cases j <;> norm_num [Pi.single_apply,vertex,lift,column]

private theorem segment_mem (i : Fin 6) (u : ℝ) (hu : |u| ≤ 6) :
    Pi.single i u ∈ K := by
  obtain ⟨a,ha,h⟩ := axes i
  have hp : 0 < a := by linarith
  have ht : |u|/a ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (hu.trans ha)⟩
  have hm := cv.smul_mem_of_zero_mem origin h ht
  rcases le_total u 0 with hn|hn
  · rw [abs_of_nonpos hn] at hm
    convert hm using 1
    ext j
    by_cases hj : j = i <;> simp [hj]; field_simp
  · rw [abs_of_nonneg hn] at hm
    convert symmetric hm using 1
    ext j
    by_cases hj : j = i <;> simp [hj]; field_simp

theorem neighborhood : K ∈ 𝓝 (0 : X) := by
  apply Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1))
  intro x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  have he : x = ∑ i : Fin 6, (1/6 : ℝ) • Pi.single i (6*x i) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  refine cv.sum_mem (by intros; norm_num) (by norm_num) ?_
  intro i _
  apply segment_mem
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
  have hh := (norm_le_pi_norm x i).trans hx.le
  rw [Real.norm_eq_abs] at hh
  linarith

theorem absorbs : Absorbent ℝ K := absorbent_nhds_zero neighborhood

theorem step_bound {v : X → X} (hv : Safe v)
    (hh : ∀ (a : ℝ) z, v (a • z) = a • v z) (x : X) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, gauge K (x + h • v x) ≤ gauge K x := by
  obtain ⟨s,hs,hv⟩ := hv
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with h hp hlt
  change 0 < h at hp
  apply le_of_forall_gt
  intro r hr
  obtain ⟨b,hb,hbr,y,hy,rfl⟩ := exists_lt_of_gauge_lt absorbs hr
  rw [hh,smul_comm h,← smul_add]
  apply lt_of_le_of_lt _ hbr
  apply gauge_le_of_mem hb.le
  refine ⟨y + h • v y,?_,rfl⟩
  have ht : h/s ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hs).mpr (le_of_lt hlt)⟩
  have hm := cv.lineMap_mem hy (hv y hy) ht
  simpa [AffineMap.lineMap_apply_module',smul_smul,div_mul_cancel₀ _ hs.ne',add_comm] using hm


theorem right_bound {f : ℝ → X} {t : ℝ} {v : X → X} (hv : Safe v)
    (hh : ∀ (a : ℝ) z, v (a • z) = a • v z)
    (hd : HasDerivWithinAt f (v (f t)) (Ici t) t) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ u in 𝓝[>] t, slope (gauge K ∘ f) t u < r := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
    (hd.mono Ioi_subset_Ici_self)
  have hg := (continuous_gauge cv neighborhood).continuousAt.tendsto.comp
    (hs.sub (tendsto_const_nhds (x := v (f t))))
  rw [sub_self,gauge_zero] at hg
  have ht : Tendsto (fun u => u-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi t) (a := t))).sub
        (tendsto_const_nhds (x := t)))
    · filter_upwards [self_mem_nhdsWithin] with u hu using (show 0 < u-t from sub_pos.mpr hu)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (step_bound hv hh (f t)),
    hg.eventually (gt_mem_nhds hr)] with u hu ha hb
  have hp : 0 < u-t := sub_pos.mpr hu
  change gauge K (slope f t u - v (f t)) < r at hb
  have he : f u = f t + (u-t) • v (f t) + (u-t) • (slope f t u - v (f t)) := by
    rw [smul_sub,sub_smul_slope,vsub_eq_sub]
    abel
  have hi := gauge_add_le cv absorbs (f t + (u-t) • v (f t)) ((u-t) • (slope f t u - v (f t)))
  rw [← he,gauge_smul_of_nonneg hp.le,smul_eq_mul] at hi
  rw [slope_def_field,div_lt_iff₀ hp]
  simp only [Function.comp_apply]
  linarith only [hi,ha,mul_lt_mul_of_pos_left hb hp]

theorem nonincrease {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ v : X → X, Safe v ∧ (∀ (c : ℝ) z, v (c • z) = c • v z) ∧
      HasDerivWithinAt f (v (f t)) (Ici t) t) :
    gauge K (f b) ≤ gauge K (f a) := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := gauge K ∘ f) (B := fun _ => gauge K (f a)) (B' := fun _ => 0)
    ((continuous_gauge cv neighborhood).comp_continuousOn hc) le_rfl continuousOn_const
    (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hab)
  intro t ht r hr
  obtain ⟨v,hv,hh,h⟩ := hd t ht
  exact (right_bound hv hh h r hr).frequently

#print axioms nonincrease
end
end GlobalEnvZ.Ball
