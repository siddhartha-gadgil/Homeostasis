import NetSlowCoreBoundaryRim
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}

structure Edge (k : Nine.Rates) (m E R : ℝ) (p : Species) (S : Set Species) : Prop where
  minimal : Minimal (invariant k m E R) S
  near : S ⊆ closure (basin k m E R p)
  disjoint : Disjoint S (basin k m E R p)
  out : p ∉ S
  nonzero : ∀ x ∈ S, velocity k m E R x ≠ 0
  stock : m = 0 → ∀ x ∈ S, 0 < Critical.W k x

theorem extract (h : Failure k m E R p z) : ∃ S, Edge k m E R p S := by
  obtain ⟨x,hx,cl,far⟩ := point h
  obtain ⟨hk,hm,he,hr⟩ := h.par
  obtain ⟨y,eq,o⟩ := orbit_exists hk hm he hr hx.1
  have a : Failure k m E R p y := by
    refine ⟨h.par,h.super,h.pos,h.total,eq.symm ▸ allowed (k := k) hx.1 hx.2,
      fun t ht => (o t ht).2.2,?_⟩
    intro lim
    obtain ⟨δ,pd,trap⟩ := relative_trap hk hm h.pos h.total 1 one_pos
    obtain ⟨t,ht,l⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (lim.eventually (Metric.ball_mem_nhds p pd))).exists
    obtain ⟨ε,pe,f⟩ := o.follow ht (sub_pos.mpr (show dist (y t) p < δ from l))
    obtain ⟨v,⟨hv,no⟩,b⟩ := Metric.mem_closure_iff.mp far ε pe
    obtain ⟨w,ew,ow⟩ := orbit_exists hk hm he hr hv.1
    have d := f w ow (by rwa [ew,eq,dist_comm])
    have e := (trap _ (ow.shift ht) (by
      rw [zero_add]; linarith only [d,dist_triangle (w t) (y t) p])).1
    exact no ⟨w,ew,Flat.unshift e,ow⟩
  obtain ⟨c,out,hw⟩ := a.limit_core
  have ev := (eventually_ge_atTop (0:ℝ)).mono fun t ht => o.mem t ht
  obtain ⟨w,_,l⟩ := (pool_compact E R).exists_mapClusterPt_of_frequently ev.frequently
  obtain ⟨T,sub,mi⟩ := minimal_core (S := {u | MapClusterPt u atTop y}) ⟨c,w,l⟩
  have no : p ∉ T := fun hp => out (sub hp)
  refine ⟨T,mi,?_,avoids mi.1.1 no,no,?_,fun e x hx => hw e x (sub hx)⟩
  · intro v hv
    exact isClosed_closure.mem_of_mapClusterPt (show MapClusterPt v atTop y from sub hv)
      ((eventually_ge_atTop 0).mono fun t ht => o.preserve (eq.symm ▸ cl) t ht)
  intro v hv dv
  rcases Eight.at_rest hk hm he hr h.pos h.total
    ⟨c.nonneg _ (sub hv),c.totals _ (sub hv)⟩ dv with rfl|⟨e,eq⟩
  · exact no hv
  have pos := hw e v (sub hv)
  rw [eq] at pos
  simp [Critical.W,corner] at pos

end Rim
#print axioms Rim.extract
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
