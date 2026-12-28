import NetSlowCoreBoundaryClosed
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Sensor
variable {z : ℝ → Species}

theorem closed_stock (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : Growth.Y k < R)
    (h : Orbit k 0 E R z) (start : z 0 ≠ Critical.corner E R) (x : Species)
    (hx : MapClusterPt x atTop z) :
    min (R-Growth.Y k) (E+R) ≤ Critical.W k x := by
  have a := h 0 le_rfl
  have w : 0 < Critical.W k (z 0) :=
    lt_of_le_of_ne (Critical.lower hk _ a.1).1
      (fun e => start (Critical.W_zero hk _ a.1 a.2.1 e.symm))
  apply barrier hk le_rfl he (orbit_core h) _ x hx
  intro _ y hy
  apply lt_of_lt_of_le (lt_min (sub_pos.mpr hr) w)
  apply (isClosed_le continuous_const (Critical.continuous_W k)).mem_of_mapClusterPt hy
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact Critical.persistence hk z a.2.1 (fun v hv => (h v hv).1) (fun v hv => (h v hv).2.2) t ht

theorem closed_gap (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hy : Growth.Y k < R)
    (hp : Growth.PositiveSteady k 0 E R p) (tp : envzCons p = ![E,R]) :
    ∃ K : Set Point, IsCompact K ∧ (∀ q x, (q,x) ∈ K → valid q x) ∧
      (∀ a ∈ K, a.1.2.1 = 0) ∧ ∀ z, Orbit k 0 E R z → z 0 ≠ Critical.corner E R →
        ¬Tendsto z atTop (𝓝 p) → ∀ x, MapClusterPt x atTop z → ((k,0,E,R,p),x) ∈ K := by
  obtain ⟨d,hd,trap⟩ := capture_closed hk tp hp
  let A := pool E R ∩ {x | min (R-Growth.Y k) (E+R) ≤ Critical.W k x} ∩
    {x | d ≤ dist x p}
  have ca : IsCompact A := ((pool_compact E R).inter_right
    (isClosed_le continuous_const (Critical.continuous_W k))).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  refine ⟨{(k,0,E,R,p)} ×ˢ A,isCompact_singleton.prod ca,?_,?_,?_⟩
  · rintro q x ⟨hq,⟨hx,w⟩,b⟩
    obtain rfl : q = (k,0,E,R,p) := hq
    exact ⟨hx,hk,le_rfl,he,hp,tp,fun _ => (lt_min (sub_pos.mpr hy) (add_pos he hr)).trans_le w,
      fun e => (dist_pos.mp (hd.trans_le b)) e.symm⟩
  · rintro ⟨q,x⟩ ⟨hq,_⟩
    obtain rfl : q = (k,0,E,R,p) := hq
    rfl
  intro z h st bad x hx
  have c := orbit_core h
  refine ⟨rfl,⟨⟨c.nonneg x hx,c.totals x hx⟩,closed_stock hk he hy h st x hx⟩,?_⟩
  change d ≤ dist x p
  apply le_of_not_gt
  intro e
  obtain ⟨u,hu,nu⟩ := ((hx.frequently (Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball p d from e))).and_eventually
    (eventually_ge_atTop 0)).exists
  exact bad (Flat.unshift (trap _ (h.shift nu) (by rw [zero_add]; exact hu)))

#print axioms closed_stock
#print axioms closed_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
