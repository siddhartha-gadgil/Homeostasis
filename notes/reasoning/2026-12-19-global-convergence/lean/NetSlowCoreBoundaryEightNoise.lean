import NetSlowCoreBoundaryEight
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open Sensor
variable {D : Set Robust.Params}
theorem noisy (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → (m = 0 → Growth.Y k < R) →
        Growth.PositiveSteady k m E R p → envzCons p = ![E,R] →
        Sensor.admissible m E R (z 0) →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ∀ᶠ b in atTop, ∀ (i : Fin 8) (w : ℝ → ℝ),
          dist (w 0) (z b i) ≤ ε → (∀ t ∈ T, dist (w t) (z (b+t) i) ≤ ε) →
          (Tendsto z atTop (𝓝 p) ↔ ∀ t ∈ T, dist (w t) (w 0) ≤ 4*ε) := by
  obtain ⟨T,nt,e,pe,test⟩ := uniform_readings hc hv
  refine ⟨T,nt,e/8,by positivity,?_⟩
  intro k m E R p z hd hy hp tp start dz
  by_cases h : Tendsto z atTop (𝓝 p)
  · obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp h (e/8) (by positivity)
    filter_upwards [eventually_ge_atTop B] with b hb i w a c
    refine ⟨fun _ t ht => ?_,fun _ => h⟩
    have l : dist (z (b+t) i) (p i) < e/8 :=
      (dist_le_pi_dist _ _ i).trans_lt (hB _ (hb.trans (le_add_of_nonneg_right (nt t ht))))
    have r : dist (z b i) (p i) < e/8 := (dist_le_pi_dist _ _ i).trans_lt (hB _ hb)
    linarith only [a,c t ht,l,r,dist_triangle_right (w t) (w 0) (p i),
      dist_triangle (w t) (z (b+t) i) (p i),dist_triangle (w 0) (z b i) (p i)]
  filter_upwards [test hd hy hp tp start dz] with b hb i w a c
  refine ⟨fun r => (h r).elim,fun f => (hb i).mpr (fun t ht => ?_)⟩
  linarith only [a,c t ht,f t ht,pe,dist_triangle_left (z (b+t) i) (z b i) (w t),
    dist_triangle (w t) (w 0) (z b i)]

end Eight
#print axioms Eight.noisy
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
