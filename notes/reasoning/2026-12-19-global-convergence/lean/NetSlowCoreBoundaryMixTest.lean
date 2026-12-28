import NetSlowCoreBoundaryMixVary
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
namespace Mixed
variable {D : Set Robust.Params} {z : ℝ → Species}

theorem settles (lim : Tendsto z atTop (𝓝 p)) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ b in atTop, ∀ α ∈ Icc (0 : ℝ) 1, ∀ t ≥ (0:ℝ),
      dist (read α (z (b+t))) (read α (z b)) ≤ ε := by
  obtain ⟨B,hB⟩ := Metric.tendsto_atTop.mp lim (ε/4) (by positivity)
  filter_upwards [eventually_ge_atTop B] with b hb α ha t ht
  have d : dist (z (b+t)) (z b) < ε/2 := by
    linarith only [hB b hb,hB (b+t) (hb.trans (le_add_of_nonneg_right ht)),
      dist_triangle_right (z (b+t)) (z b) p]
  have f (i) : |z (b+t) i - z b i| ≤ ε/2 := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ i).trans d.le
  rw [Real.dist_eq,read,read,show ∀ a b c d : ℝ, a+α*b-(c+α*d) = a-c+α*(b-d) by
    intros; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg ha.1]
  linarith only [f 6,(mul_le_of_le_one_left (abs_nonneg _) ha.2).trans (f 7)]

theorem uniform_readings (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > (0:ℝ),
      ∀ {k : Nine.Rates} {m E R : ℝ} {p : Species} {z : ℝ → Species},
        (k,m,E,R) ∈ D → (m = 0 → Growth.Y k < R) →
        Growth.PositiveSteady k m E R p → envzCons p = ![E,R] →
        Sensor.admissible m E R (z 0) →
        (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
        ∀ᶠ b in atTop, ∀ α ∈ Icc (0 : ℝ) 1,
          (Tendsto z atTop (𝓝 p) ↔
            ∀ t ∈ T, dist (read α (z (b+t))) (read α (z b)) ≤ ε) := by
  have c : Continuous (Function.uncurry read) := by unfold Function.uncurry read; fun_prop
  obtain ⟨T,nt,e,pe,test⟩ := change_test hc hv (isCompact_Icc (a := (0:ℝ)) (b := 1))
    read c (fun _ ha => moves ha.1 ha.2)
  refine ⟨T,nt,e,pe,?_⟩
  intro k m E R p z hd hy hp tp start dz
  by_cases h : Tendsto z atTop (𝓝 p)
  · filter_upwards [settles h pe] with b hb α ha
    exact ⟨fun _ t ht => hb α ha t (nt t ht),fun _ => h⟩
  filter_upwards [test hd ⟨hv _ hd,hy,hp,tp,start,dz,h⟩] with b hb α ha
  obtain ⟨t,ht,a⟩ := hb α ha
  exact ⟨fun r => (h r).elim,fun r => (a.not_ge (r t ht)).elim⟩

end Mixed
#print axioms Mixed.uniform_readings
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
