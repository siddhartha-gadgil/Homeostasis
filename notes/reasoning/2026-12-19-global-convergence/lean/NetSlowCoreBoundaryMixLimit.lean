import NetSlowCoreBoundaryMixTest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Sensor
variable {z : ℝ → Species}

theorem no_flat (h : Failure k m E R p z) (g : Species → ℝ) (cg : Continuous g)
    (v : varies g) {y : ℝ} (lim : Tendsto (fun t => g (z t)) atTop (𝓝 y)) : False := by
  obtain ⟨M,b⟩ := common_box k m E R h.par.2.1 {z 0} isCompact_singleton
  have ev : ∀ᶠ t in atTop, z t ∈ Icc (0:Species) (fun _ => E+M+(R+M)) :=
    (eventually_ge_atTop 0).mono fun t ht => (b _ rfl h.run.nn h.deriv _ ht).1
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently ev.frequently
  obtain ⟨c,out,hw⟩ := h.limit_core
  have good (u) (hu : MapClusterPt u atTop z) : valid (k,m,E,R,p) u :=
    ⟨⟨c.nonneg _ hu,c.totals _ hu⟩,h.par.1,h.par.2.1,h.par.2.2.1,h.pos,h.total,
      fun e => hw e u hu,fun (e : p = u) => out (by rw [e]; exact hu)⟩
  obtain ⟨u,hu,n⟩ := v (k,m,E,R,p) _ ⟨c,x,hx⟩ good y
  obtain ⟨ψ,l,t⟩ := (show MapClusterPt u atTop z from hu).exists_seq_tendsto
  exact n (tendsto_nhds_unique (cg.continuousAt.tendsto.comp l) (lim.comp t))

theorem Mixed.limit (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R) (hp : Growth.PositiveSteady k m E R p)
    (tp : envzCons p = ![E,R]) (start : Sensor.admissible m E R (z 0))
    (dz : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t)
    {α y : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1)
    (lim : Tendsto (fun t => Mixed.read α (z t)) atTop (𝓝 y)) :
    Tendsto z atTop (𝓝 p) ∧ y = Mixed.read α p := by
  have c : Continuous (Mixed.read α) := by unfold Mixed.read; fun_prop
  have l : Tendsto z atTop (𝓝 p) := by
    by_contra bad
    exact no_flat ⟨⟨hk,hm,he,hr⟩,hy,hp,tp,start,dz,bad⟩ _ c (Mixed.moves ha hb) lim
  exact ⟨l,tendsto_nhds_unique lim (c.continuousAt.tendsto.comp l)⟩

#print axioms no_flat
#print axioms Mixed.limit
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
