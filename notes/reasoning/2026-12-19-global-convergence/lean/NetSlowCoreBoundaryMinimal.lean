import NetSlowCoreBoundaryFlat
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Sensor LeanTheory.LimitPaths

theorem returns (h : Minimal (invariant k m E R) S) {z : ℝ → Species}
    (mem : ∀ t, z t ∈ S) (d : ∀ t, HasDerivAt z (velocity k m E R (z t)) t) :
    ∀ x ∈ S, MapClusterPt x atTop z := by
  let T := {x | MapClusterPt x atTop z}
  have c := h.1.1
  have sub : T ⊆ S := fun _ hx => c.compact.isClosed.mem_of_mapClusterPt hx
    (Eventually.of_forall mem)
  obtain ⟨x,_,hx⟩ := c.compact.exists_mapClusterPt_of_frequently
    (show ∀ᶠ t in atTop, z t ∈ S from Eventually.of_forall mem).frequently
  suffices invariant k m E R T from fun _ hy => h.2 this sub hy
  refine ⟨⟨c.compact.of_isClosed_subset isClosed_setOfPred_clusterPt sub,
    fun _ hy => c.totals _ (sub hy),fun _ hy => c.nonneg _ (sub hy),?_⟩,x,hx⟩
  intro w hw
  have eq (a : Species) : MapClusterPt a (late Unit) (Function.uncurry (fun _ : Unit => z)) ↔
      MapClusterPt a atTop z := by
    change ClusterPt a (map (z ∘ Prod.snd) (comap Prod.snd atTop : Filter (Unit × ℝ))) ↔ _
    rw [← Filter.map_map,Filter.map_comap_of_surjective (fun t => ⟨((),t),rfl⟩)]
    rfl
  obtain ⟨g,hg,hs,dg⟩ := family_lift _ (smooth_velocity k m E R).continuous
    (fun _ : Unit => z) _ c.compact (fun _ t _ => mem t)
    (fun _ t _ => d t) w ((eq w).mpr hw)
  exact ⟨g,hg,fun t => (eq _).mp (hs t),fun t => hasDerivAt_pi.mpr (dg t)⟩

#print axioms returns

end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
