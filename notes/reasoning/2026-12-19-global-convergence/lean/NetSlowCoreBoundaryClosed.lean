import NetSlowCoreBoundaryBarrier
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Sensor LeanTheory.LimitPaths
variable {z : ℝ → Species}

theorem orbit_core (h : Orbit k m E R z) :
    Critical.Core k m E R {x | MapClusterPt x atTop z} := by
  have mem (t) (ht : 0 ≤ t) := h.mem t ht
  have hd (t) (ht : 0 ≤ t) := (h t ht).2.2
  have kc := pool_compact E R
  have sub : {x | MapClusterPt x atTop z} ⊆ pool E R := fun _ hx =>
    kc.isClosed.mem_of_mapClusterPt hx ((eventually_ge_atTop 0).mono mem)
  refine ⟨kc.of_isClosed_subset isClosed_setOfPred_clusterPt sub,
    fun _ hy => (sub hy).2,fun _ hy => (sub hy).1,?_⟩
  intro w hw
  have eq (a : Species) : MapClusterPt a (LeanTheory.LimitPaths.late Unit) (Function.uncurry (fun _ : Unit => z)) ↔
      MapClusterPt a atTop z := by
    change ClusterPt a (map (z ∘ Prod.snd) (comap Prod.snd atTop : Filter (Unit × ℝ))) ↔ _
    rw [← Filter.map_map,Filter.map_comap_of_surjective (fun t => ⟨((),t),rfl⟩)]
    rfl
  obtain ⟨g,hg,hs,dg⟩ := family_lift _ (smooth_velocity k m E R).continuous
    (fun _ : Unit => z) _ kc (fun _ => mem) (fun _ => hd) w ((eq w).mpr hw)
  exact ⟨g,hg,fun t => (eq _).mp (hs t),fun t => hasDerivAt_pi.mpr (dg t)⟩

theorem capture_closed (hk : ∀ i, 0 < k i) (tp : envzCons p = ![E,R]) (hp : Growth.PositiveSteady k 0 E R p) :
    ∃ d > 0, ∀ z, Orbit k 0 E R z → dist (z 0) p < d → Tendsto z atTop (𝓝 p) := by
  obtain ⟨d,hd,c,hc,K,hK,bound⟩ := Growth.Jacobian.balanced_closed_local hk hp
  refine ⟨d,hd,?_⟩
  intro y h hy
  rw [dist_eq_norm] at hy
  have est (t : ℝ) (ht : 0 ≤ t) :
      ‖y t-p‖^2 ≤ K * Real.exp (-c*t) * ‖y 0-p‖^2 :=
    bound y (t+1) (fun s hs => (h s hs.1).2.2.hasDerivWithinAt)
      (fun s hs => (h s hs.1).2.1.trans tp.symm) hy t ⟨ht,by linarith⟩
  apply Metric.tendsto_atTop.mpr
  intro r hr
  have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hc)).const_mul K).mul_const (‖y 0-p‖^2)
  rw [mul_zero,zero_mul] at lim
  obtain ⟨T,hT⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (pow_pos hr 2)))
  refine ⟨max T 0,fun t ht => ?_⟩
  have a := hT t ((le_max_left _ _).trans ht)
  change K * Real.exp (-(c*t)) * ‖y 0-p‖^2 < r^2 at a
  rw [← neg_mul] at a
  rw [dist_eq_norm]
  nlinarith only [hr,(est t ((le_max_right _ _).trans ht)).trans_lt a]

#print axioms orbit_core
#print axioms capture_closed
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
