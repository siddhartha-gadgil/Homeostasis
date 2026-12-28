import NetSlowCoreBoundaryRimFlow
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
variable (q : Model k E R (region m E R))

structure Close (q : Model k E R (region m E R)) (S : Set Species) (x y : Species) : Prop where
  base : x ∈ S
  state : y ∈ pool E R
  diff : y ≠ x
  min : ∀ t ≥ 0, ∀ w ∈ S, dist y x ≤ dist (q.move t y) w

set_option maxHeartbeats 600000 in
theorem nearest (hm : 0 ≤ m) (h : Edge k m E R p S) {ε : ℝ} (pe : 0 < ε) :
    ∃ x y, Close q S x y ∧ dist y x < ε := by
  have c := h.minimal.1.1
  obtain ⟨a,ha,ma⟩ := c.compact.exists_isMinOn h.minimal.1.2 (show ContinuousOn
    (fun w => dist p w) S from (continuous_const.dist continuous_id).continuousOn)
  have pos : 0 < dist p a := dist_pos.mpr fun e => h.out (e.symm ▸ ha)
  obtain ⟨v,⟨z,ez,l,d⟩,b⟩ := Metric.mem_closure_iff.mp (h.near ha) _ (lt_min pe (half_pos pos))
  have o : Orbit k m E R z := d
  have e : dist (z 0) a < min ε (dist p a/2) := by rwa [ez,dist_comm]
  obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp l _ (half_pos pos)
  let A := Icc 0 (max T 0)
  have ca : IsCompact A := isCompact_Icc
  have j : (0:ℝ) ∈ A := ⟨le_rfl,le_max_right _ _⟩
  have f : ContinuousOn (fun w : ℝ × Species => dist (z w.1) w.2) (A ×ˢ S) := by
    intro w hw
    apply ContinuousAt.continuousWithinAt
    exact (((o w.1 hw.1.1).2.2.continuousAt.comp continuous_fst.continuousAt).dist
      continuous_snd.continuousAt)
  obtain ⟨⟨s,x⟩,⟨hs,hx⟩,small⟩ := (ca.prod c.compact).exists_isMinOn
    ⟨(0,a),j,ha⟩ f
  have u : dist (z s) x < min ε (dist p a/2) :=
    lt_of_le_of_lt (small (show (0,a) ∈ A ×ˢ S from ⟨j,ha⟩)) e
  refine ⟨x,z s,⟨hx,o.mem s hs.1,?_,?_⟩,(lt_min_iff.mp u).1⟩
  · intro eq
    apply Set.disjoint_left.mp h.disjoint hx
    exact ⟨fun t => z (t+s),by simpa using eq,l.comp (tendsto_atTop_add_const_right _ s tendsto_id),o.shift hs.1⟩
  intro t ht w hw
  have g := forward q hm (o.shift hs.1) t ht
  rw [zero_add] at g
  change q.move t (z s) = z (t+s) at g
  rw [g]
  rcases le_total (t+s) (max T 0) with lt|lt
  · exact small (a := (t+s,w)) (show (t+s,w) ∈ A ×ˢ S from ⟨⟨add_nonneg ht hs.1,lt⟩,hw⟩)
  have lo : dist p a ≤ dist p w := ma hw
  linarith only [lo,(lt_min_iff.mp u).2,hT (t+s) ((le_max_left _ _).trans lt),
    dist_triangle_left p w (z (t+s))]

end Rim
#print axioms Rim.nearest
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
