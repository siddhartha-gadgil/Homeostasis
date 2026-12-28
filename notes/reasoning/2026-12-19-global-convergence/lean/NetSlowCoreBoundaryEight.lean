import NetSlowCoreBoundaryAllMoves
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open Sensor
variable {z : ℝ → Species}

theorem limit {i : Fin 8} (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R) (hp : Growth.PositiveSteady k m E R p)
    (tp : envzCons p = ![E,R]) (start : Sensor.admissible m E R (z 0))
    (dz : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t)
    {y : ℝ} (lim : Tendsto (fun t => z t i) atTop (𝓝 y)) :
    Tendsto z atTop (𝓝 p) ∧ y = p i := by
  have l : Tendsto z atTop (𝓝 p) := by
    by_contra bad
    exact no_flat ⟨⟨hk,hm,he,hr⟩,hy,hp,tp,start,dz,bad⟩ _ (continuous_apply i) (moves i) lim
  exact ⟨l,tendsto_nhds_unique lim ((continuous_apply i).continuousAt.tendsto.comp l)⟩


variable {D : Set Robust.Params}
theorem uniform_readings (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → (m = 0 → Growth.Y k < R) →
        Growth.PositiveSteady k m E R p → envzCons p = ![E,R] →
        Sensor.admissible m E R (z 0) →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ∀ᶠ b in atTop, ∀ i : Fin 8, (Tendsto z atTop (𝓝 p) ↔
            ∀ t ∈ T, dist (z (b+t) i) (z b i) ≤ ε) := by
  have c : Continuous (Function.uncurry (fun (i : Fin 8) (x : Species) => x i)) :=
    continuous_prod_of_discrete_left.mpr fun i => continuous_apply i
  obtain ⟨T,nt,e,pe,test⟩ := change_test hc hv (isCompact_univ (X := Fin 8))
    (fun i x => x i) c (fun i _ => moves i)
  refine ⟨T,nt,e,pe,?_⟩
  intro k m E R p z hd hy hp tp start dz
  by_cases h : Tendsto z atTop (𝓝 p)
  · obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp h (e/2) (by positivity)
    filter_upwards [eventually_ge_atTop B] with b hb i
    refine ⟨fun _ t ht => (dist_le_pi_dist _ _ i).trans ?_,fun _ => h⟩
    linarith only [hB b hb,hB (b+t) (hb.trans (le_add_of_nonneg_right (nt t ht))),
      dist_triangle_right (z (b+t)) (z b) p]
  filter_upwards [test hd ⟨hv _ hd,hy,hp,tp,start,dz,h⟩] with b hb i
  obtain ⟨t,ht,a⟩ := hb i (mem_univ _)
  exact ⟨fun r => (h r).elim,fun r => (a.not_ge (r t ht)).elim⟩


end Eight
#print axioms Eight.limit
#print axioms Eight.uniform_readings
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
