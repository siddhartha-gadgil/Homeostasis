import FlatRun
namespace GlobalEnvZ.Flat
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

open Sensor

/-- One late observation window and one tolerance work simultaneously
for every sufficiently fine uniform sampling interval. -/
theorem regular_grid (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ L > (0:ℝ), ∃ ε > (0:ℝ), ∃ h > (0:ℝ),
      ∀ z : ℝ → Species, 0 ≤ z 0 →
      (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ᶠ s in atTop, ∀ δ ∈ Ioc (0:ℝ) h, (Tendsto z atTop (𝓝 p) ↔
        ∀ n : ℕ, n*δ ≤ L → dist (z (s+n*δ) 6) (z s 6) ≤ ε) := by
  obtain ⟨T,nt,ε,pe,test⟩ := late_samples hk hm he hr hp
  obtain ⟨L,hL⟩ := T.finite_toSet.bddAbove
  let K := Icc (0:Species) (fun _ => E+1+(R+1))
  have c : IsCompact K := isCompact_Icc
  have f : Continuous (fun v => velocity k m E R v 6) :=
    (continuous_apply 6).comp (smooth_velocity k m E R).continuous
  obtain ⟨B,hB⟩ := c.exists_bound_of_continuousOn f.continuousOn
  let C := max B 1
  have pc : 0 < C := lt_max_of_lt_right one_pos
  refine ⟨max L 1,lt_max_of_lt_right one_pos,ε/2,half_pos pe,ε/2/C,
    div_pos (half_pos pe) pc,?_⟩
  intro z hz hd
  by_cases lim : Tendsto z atTop (𝓝 p)
  · obtain ⟨S,hs⟩ := Metric.tendsto_atTop.mp lim (ε/4) (by positivity)
    filter_upwards [eventually_ge_atTop S] with s l δ hδ
    refine iff_of_true lim ?_
    intro n _
    have a := (dist_le_pi_dist (z s) p 6).trans_lt (hs s l)
    have b := (dist_le_pi_dist (z (s+n*δ)) p 6).trans_lt
      (hs _ (l.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ.1.le))))
    linarith only [a,b,dist_triangle_right (z (s+n*δ) 6) (z s 6) (p 6)]
  obtain ⟨w,_,_,nw,uniq⟩ := initial_value k m E R hk hm.le he hr _ hz
  have run : Run k m E R z := ⟨fun t ht => by rw [uniq z rfl hd ht]; exact nw _ ht,hd⟩
  obtain ⟨S,hs⟩ := eventually_atTop.mp (run.enter hm)
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop 0,test z hz hd] with s hS ns check δ hδ
  refine iff_of_false lim ?_
  intro quiet
  apply lim
  apply check.mpr
  intro t ht
  have a := nt t ht
  have d := hδ.1
  let n := ⌊t/δ⌋₊
  have le : (n:ℝ)*δ ≤ t := (le_div_iff₀ d).mp (Nat.floor_le (div_nonneg a d.le))
  have lt : t < ((n:ℝ)+1)*δ := (div_lt_iff₀ d).mp (Nat.lt_floor_add_one (t/δ))
  have lo : s ≤ s+n*δ := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) d.le)
  have hi : s+n*δ ≤ s+t := by linarith
  have reg := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := s+n*δ) (b := s+t) (f := fun u => z u 6) (f' := fun u => velocity k m E R (z u) 6)
    (C := C) (fun u hu => (hasDerivAt_pi.mp (hd u (ns.trans (lo.trans hu.1))) 6).hasDerivWithinAt)
    (fun u hu => (hB _ (hs u (hS.trans (lo.trans hu.1)))).trans (le_max_left _ _))
    _ (right_mem_Icc.mpr hi)
  rw [← dist_eq_norm] at reg
  have v := quiet n (le.trans ((hL ht).trans (le_max_left _ _)))
  have r : C*δ ≤ ε/2 := (le_div_iff₀' pc).mp hδ.2
  linarith only [dist_triangle (z (s+t) 6) (z (s+n*δ) 6) (z s 6),reg,v,r,
    mul_lt_mul_of_pos_left lt pc]

#print axioms regular_grid
/-- Deterministic observation errors are allowed, uniformly over sampling
grids and without any regularity or stochastic model for the errors. -/
theorem noisy_grid (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ L > (0:ℝ), ∃ ε > (0:ℝ), ∃ h > (0:ℝ),
      ∀ z : ℝ → Species, 0 ≤ z 0 →
      (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ᶠ s in atTop, ∀ δ ∈ Ioc (0:ℝ) h, ∀ v : ℕ → ℝ,
        (∀ n : ℕ, n*δ ≤ L → dist (v n) (z (s+n*δ) 6) ≤ ε/4) →
        (Tendsto z atTop (𝓝 p) ↔ ∀ n : ℕ, n*δ ≤ L → dist (v n) (v 0) ≤ ε) := by
  obtain ⟨L,hL,ε,he',h,hh,grid⟩ := regular_grid hk hm he hr hp
  refine ⟨L,hL,ε/2,half_pos he',h,hh,?_⟩
  intro z hz hd
  by_cases lim : Tendsto z atTop (𝓝 p)
  · obtain ⟨S,hs⟩ := Metric.tendsto_atTop.mp lim (ε/8) (by positivity)
    filter_upwards [eventually_ge_atTop S] with s l δ hδ v err
    refine iff_of_true lim ?_
    intro n hn
    have a := (dist_le_pi_dist (z s) p 6).trans_lt (hs s l)
    have b := (dist_le_pi_dist (z (s+n*δ)) p 6).trans_lt
      (hs _ (l.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hδ.1.le))))
    have e := err 0 (by simpa using hL.le)
    simp only [Nat.cast_zero,zero_mul,add_zero] at e
    linarith only [a,b,e,err n hn,dist_triangle_right (v n) (v 0) (p 6),
      dist_triangle (v n) (z (s+n*δ) 6) (p 6),dist_triangle (v 0) (z s 6) (p 6)]
  filter_upwards [grid z hz hd] with s test δ hδ v err
  refine iff_of_false lim ?_
  intro quiet
  apply lim
  apply (test δ hδ).mpr
  intro n hn
  have e := err 0 (by simpa using hL.le)
  simp only [Nat.cast_zero,zero_mul,add_zero] at e
  linarith only [he',quiet n hn,err n hn,e,dist_triangle (v n) (v 0) (z s 6),
    dist_triangle_left (z (s+n*δ) 6) (z s 6) (v n)]

#print axioms noisy_grid

end
end GlobalEnvZ.Flat
