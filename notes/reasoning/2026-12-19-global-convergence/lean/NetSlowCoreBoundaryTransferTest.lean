import NetSlowCoreBoundaryTransfer
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
open Sensor
variable {D : Set Robust.Params}

theorem uniform_readings (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → (m = 0 → Growth.Y k < R) →
        Growth.PositiveSteady k m E R p → envzCons p = ![E,R] →
        Sensor.admissible m E R (z 0) →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ∀ᶠ b in atTop, (Tendsto z atTop (𝓝 p) ↔
            ∀ t ∈ T, dist (z (b+t) 5) (z b 5) ≤ ε) := by
  obtain ⟨T,nt,e,pe,test⟩ := change_test hc hv (isCompact_singleton (x := (0:ℝ)))
    (fun _ x => x 5) ((continuous_apply 5).comp continuous_snd) (fun _ _ => moves)
  refine ⟨T,nt,e,pe,?_⟩
  intro k m E R p z hd hy hp tp start dz
  by_cases h : Tendsto z atTop (𝓝 p)
  · obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp h (e/2) (by positivity)
    filter_upwards [eventually_ge_atTop B] with b hb
    refine ⟨fun _ t ht => (dist_le_pi_dist _ _ 5).trans ?_,fun _ => h⟩
    linarith only [hB b hb,hB (b+t) (hb.trans (le_add_of_nonneg_right (nt t ht))),
      dist_triangle_right (z (b+t)) (z b) p]
  filter_upwards [test hd ⟨hv _ hd,hy,hp,tp,start,dz,h⟩] with b hb
  obtain ⟨t,ht,a⟩ := hb 0 rfl
  exact ⟨fun r => (h r).elim,fun r => (a.not_ge (r t ht)).elim⟩

end Transfer
#print axioms Transfer.uniform_readings
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
