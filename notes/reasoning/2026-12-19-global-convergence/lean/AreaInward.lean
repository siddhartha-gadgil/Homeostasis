import ConvexFlow

namespace GlobalEnvZ.Area
open Flow Set Filter Topology
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- A strict inward estimate at a single point, allowing a forcing term.
Only the gauge of the error at that point is needed. -/
theorem inward {v : X → X} {f : ℝ → X} {t a : ℝ} {e : X}
    (b : Body K) (hv : Safe K v) (hh : ∀ (c : ℝ) z, v (c • z) = c • v z)
    (ha : 0 ≤ a) (err : gauge K e < a*gauge K (f t))
    (hd : HasDerivAt f (v (f t) - a • f t + e) t) :
    ∀ᶠ u in 𝓝[>] t, gauge K (f u) < gauge K (f t) := by
  let g := fun u => (1+a*(u-t)) • f u - (u-t) • e
  have eq : g t = f t := by simp [g]
  have dg : HasDerivAt g (v (g t)) t := by
    have h := (hasDerivAt_id' t).sub_const t
    rw [eq]
    convert ((((h.const_mul a).const_add 1).smul hd).sub (h.smul_const e)) using 1
    simp
    abel
  have bound := right_bound b hv hh dg.hasDerivWithinAt _ (sub_pos.mpr err)
  filter_upwards [self_mem_nhdsWithin,bound] with u hu h
  have hp : 0 < u-t := sub_pos.mpr hu
  have pos : 0 < 1+a*(u-t) := by positivity
  rw [slope_def_field,div_lt_iff₀ hp] at h
  simp only [Function.comp_apply,eq] at h
  have sub := gauge_add_le b.cv b.absorbs (g u) ((u-t) • e)
  have he : g u + (u-t) • e = (1+a*(u-t)) • f u := sub_add_cancel _ _
  rw [he,gauge_smul_of_nonneg hp.le,gauge_smul_of_nonneg pos.le,smul_eq_mul,smul_eq_mul] at sub
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [sub,h]

#print axioms inward
theorem phase_inward {f : ℝ → ℝ} {t a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (he : |f t| = r) (hd : HasDerivAt f (-a*f t) t) :
    ∀ᶠ u in 𝓝[>] t, |f u| < r := by
  have neg : -a*f t*f t + f t*(-a*f t) < 0 := by
    rw [← he] at hr
    have hp := mul_pos ha (sq_pos_of_ne_zero (abs_pos.mp hr))
    linarith
  have h := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
    ((hd.mul hd).hasDerivWithinAt)
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds neg)] with u hu hlt
  change slope (fun s => f s * f s) t u < 0 at hlt
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hu)] at hlt
  rw [← he]
  nlinarith [sq_abs (f t),sq_abs (f u),abs_nonneg (f u),abs_nonneg (f t)]

theorem tube_step {v : X → X} {f : ℝ → X} {p : ℝ → ℝ} {t a r : ℝ} {e : X}
    (b : Body K) (hv : Safe K v) (hh : ∀ (c : ℝ) z, v (c • z) = c • v z)
    (ha : 0 < a) (hr : 0 < r) (err : gauge K e < a*r)
    (edge : max (gauge K (f t)) |p t| = r)
    (hd : HasDerivAt f (v (f t) - a • f t + e) t)
    (hp : HasDerivAt p (-a*p t) t) :
    ∀ᶠ u in 𝓝[>] t, max (gauge K (f u)) |p u| < r := by
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp edge.le
  have w : ∀ᶠ u in 𝓝[>] t, gauge K (f u) < r := by
    rcases h₁.eq_or_lt with h|h
    · rw [← h] at err ⊢
      exact inward b hv hh ha.le err hd
    exact (((continuous_gauge b.cv b.neighborhood).continuousAt.tendsto.comp
      hd.continuousAt.tendsto).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have q : ∀ᶠ u in 𝓝[>] t, |p u| < r := by
    rcases h₂.eq_or_lt with h|h
    · exact phase_inward ha hr h hp
    exact (hp.continuousAt.abs.tendsto.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [w,q] with u hw hq using max_lt hw hq

#print axioms tube_step

end
end GlobalEnvZ.Area
