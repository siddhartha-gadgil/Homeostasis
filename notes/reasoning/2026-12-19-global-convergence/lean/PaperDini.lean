import ConvexFlow

namespace GlobalEnvZ.Flow
open Set Filter Topology
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

/-- Upper right Dini estimate in eventual-slope form, for any scalar shift. -/
theorem shifted_right_bound (bdy : Body K) {f : ℝ → X} {t m : ℝ} {v : X → X}
    (hv : Safe K v) (hh : ∀ (a : ℝ) z, v (a • z) = a • v z)
    (hd : HasDerivWithinAt f (v (f t) - m • f t) (Ici t) t)
    (r : ℝ) (hr : -m * gauge K (f t) < r) :
    ∀ᶠ u in 𝓝[>] t, slope (gauge K ∘ f) t u < r := by
  let a := fun u : ℝ => 1 + m*(u-t)
  have at0 : a t = 1 := by simp [a]
  have da : HasDerivAt a m t := by
    simpa [a] using (((hasDerivAt_id' t).sub_const t).const_mul m).const_add 1
  have h : HasDerivWithinAt (fun u => a u • f u) (v (a t • f t)) (Ici t) t := by
    simpa [at0] using! da.hasDerivWithinAt.smul hd
  let ε := (r + m*gauge K (f t))/2
  have ep : 0 < ε := by unfold ε; linarith
  have pos := da.continuousAt.eventually (lt_mem_nhds (show 0 < a t by rw [at0]; norm_num))
  have ct : Tendsto (fun u => m*gauge K (f u)) (𝓝[>] t) (𝓝 (m*gauge K (f t))) :=
    ((continuous_gauge bdy.cv bdy.neighborhood).continuousAt.tendsto.comp
      (hd.continuousWithinAt.mono Ioi_subset_Ici_self)).const_mul m
  have lo : ε-r < m*gauge K (f t) := by unfold ε; linarith
  filter_upwards [right_bound bdy hv hh h ε ep, self_mem_nhdsWithin,
    pos.filter_mono nhdsWithin_le_nhds, ct.eventually (lt_mem_nhds lo)] with u hb hu ha hc
  have hp : 0 < u-t := sub_pos.mpr hu
  rw [slope_def_field, div_lt_iff₀ hp] at hb ⊢
  simp only [Function.comp_apply, at0, one_smul, smul_eq_mul, gauge_smul_of_nonneg (show 0 < a u from ha).le] at hb ⊢
  change ε-r < m*gauge K (f u) at hc
  unfold a at hb
  linarith only [hb, mul_lt_mul_of_pos_right hc hp]

#print axioms shifted_right_bound
end GlobalEnvZ.Flow
