import AreaMinimal
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

variable {ε : ℝ}

theorem hit (h : Minimal (invariant k m E R) S)
    (sub : S ⊆ closure (basin k m E R p)) (he : 0 < ε) (q : Species × Species)
    (hq : q ∈ S ×ˢ S) :
    ∃ t ≥ (0:ℝ), ∃ V ∈ 𝓝 q, ∀ u ∈ V, ∀ z, Orbit k m E R z →
      z 0 = u.1 → dist (z t) u.2 < ε := by
  have c := h.1.1
  obtain ⟨y,hy,my,dy⟩ := c.lift _ hq.1
  have o : Orbit k m E R y := fun t _ => ⟨c.nonneg _ (my t),c.totals _ (my t),dy t⟩
  have ret := (recurrent h sub my dy _ hq.2).frequently
    (Metric.ball_mem_nhds q.2 (show 0 < ε/3 by positivity))
  obtain ⟨t,ht,hn⟩ := (ret.and_eventually (eventually_ge_atTop 0)).exists
  obtain ⟨δ,hd,f⟩ := o.follow hn (show 0 < ε/3 by positivity)
  refine ⟨t,hn,Metric.ball q.1 δ ×ˢ Metric.ball q.2 (ε/3),?_,?_⟩
  · exact prod_mem_nhds (Metric.ball_mem_nhds _ hd) (Metric.ball_mem_nhds _ (by positivity))
  intro u hu z oz hz
  have d := f z oz (by rw [hz,hy]; exact hu.1)
  have g := Metric.mem_ball.mp hu.2
  have l : dist (y t) q.2 < ε/3 := ht
  linarith only [d,g,l,dist_triangle (z t) (y t) u.2,dist_triangle_right (y t) u.2 q.2]

set_option maxHeartbeats 800000 in
theorem uniform_visits (h : Minimal (invariant k m E R) S)
    (sub : S ⊆ closure (basin k m E R p)) (he : 0 < ε) :
    ∃ L > (0:ℝ), ∀ z : ℝ → Species, (∀ t, z t ∈ S) →
      (∀ t, HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ s, ∀ x ∈ S, ∃ t ∈ Icc s (s+L), dist (z t) x < ε := by
  classical
  have c := h.1.1
  choose t tn V vh f using hit h sub he
  obtain ⟨I,cover⟩ := (c.compact.prod c.compact).elim_nhds_subcover' V vh
  let time := fun q : ↥(S ×ˢ S) => t q q.property
  obtain ⟨B,hB⟩ := (I.finite_toSet.image time).bddAbove
  refine ⟨max B 1,lt_max_of_lt_right one_pos,?_⟩
  intro z mz dz s x hx
  obtain ⟨q,hq⟩ := mem_iUnion.mp (cover (show (z s,x) ∈ S ×ˢ S from ⟨mz s,hx⟩))
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq
  have up : time q ≤ B := hB ⟨q,i,rfl⟩
  have d : Orbit k m E R (fun u => z (s+u)) := by
    intro u _
    refine ⟨c.nonneg _ (mz _),c.totals _ (mz _),?_⟩
    simpa [Function.comp_def] using (dz (s+u)).scomp u ((hasDerivAt_id' u).const_add s)
  exact ⟨s+time q,⟨le_add_of_nonneg_right (tn q q.property),
    add_le_add le_rfl (up.trans (le_max_left _ _))⟩,f q q.property (z s,x) hi (fun u => z (s+u)) d (by simp)⟩

#print axioms uniform_visits
end
end GlobalEnvZ.Area
