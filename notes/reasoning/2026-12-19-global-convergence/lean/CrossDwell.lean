import CrossSamples
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Flat Sensor
variable {z : ℝ → Species} {K : Set Species}


theorem dwell (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (hs : s ≠ 0) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ), ∃ d > (0:ℝ),
      ∀ z, Run k m E R z → ¬Tendsto z atTop (𝓝 p) →
        ∀ᶠ b in atTop, ∃ t ∈ T, ∀ u ∈ Icc (b+t) (b+t+d), ε < signal k p s (z u) := by
  let K := Icc (0:Species) (fun _ => E+1+(R+1))
  have c : IsCompact K := isCompact_Icc
  obtain ⟨T,nt,ε,pe,test⟩ := samples hs hk hm he hr hp c (fun _ h => h.1)
  obtain ⟨B,hB⟩ := c.exists_bound_of_continuousOn (smooth_velocity k m E R).continuous.continuousOn
  let C := max B 1
  have pc : 0 < C := lt_max_of_lt_right one_pos
  obtain ⟨δ,pd,reg⟩ := Metric.uniformContinuousOn_iff.mp
    (c.uniformContinuousOn_of_continuous (cont (k := k) (p := p) (s := s)).continuousOn)
    (ε/2) (half_pos pe)
  refine ⟨T,nt,ε/2,half_pos pe,δ/2/C,div_pos (half_pos pd) pc,?_⟩
  intro z r bad
  obtain ⟨S,hs'⟩ := eventually_atTop.mp (r.enter hm)
  filter_upwards [eventually_ge_atTop S,eventually_ge_atTop 0] with b hb nb
  obtain ⟨t,ht,hit⟩ := test _ (r.shift nb) (by simpa [K] using hs' b hb) (fun l => bad (unshift l))
  rw [add_comm t b] at hit
  refine ⟨t,ht,?_⟩
  intro u hu
  have lo := le_add_of_nonneg_right (a := b) (nt t ht)
  have bound := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := b+t) (b := u) (f := z) (f' := fun t => velocity k m E R (z t))
    (C := C) (fun v hv => (r.d v (nb.trans (lo.trans hv.1))).hasDerivWithinAt)
    (fun v hv => (hB _ (hs' v (hb.trans (lo.trans hv.1)))).trans (le_max_left _ _))
    _ (right_mem_Icc.mpr hu.1)
  rw [← dist_eq_norm] at bound
  have le : C*(u-(b+t)) ≤ δ/2 := (le_div_iff₀' pc).mp (by linarith only [hu.2])
  have a := reg _ (hs' u (hb.trans (lo.trans hu.1))) _ (hs' _ (hb.trans lo))
    (bound.trans_lt (le.trans_lt (half_lt_self pd)))
  rw [Real.dist_eq,abs_lt] at a
  linarith only [a.1,hit]

#print axioms dwell
end
end GlobalEnvZ.Crossing
