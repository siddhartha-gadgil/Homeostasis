import NetSlowCoreBoundarySamples
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Sensor LeanTheory.LimitPaths
variable {K : Set Point}

theorem hit_core (hc : IsCompact K) (G : Point → ℝ) (cg : Continuous G)
    (nn : ∀ (q : Frame) x, (q,x) ∈ K → 0 ≤ x ∧ envzCons x = ![q.2.2.1,q.2.2.2.1])
    (hit : ∀ (q : Frame) S, invariant q.1 q.2.1 q.2.2.1 q.2.2.2.1 S →
      (∀ x ∈ S, (q,x) ∈ K) → ∃ x ∈ S, 0 < G (q,x)) :
    ∀ f ∈ paths K, ∃ t ≥ (0:ℝ), 0 < G (f t) := by
  intro f hf
  let q := (f 0).1
  let z := fun t => (f t).2
  have eqf (t) : (q,z t) = f t := Prod.ext (hf t).2.1.symm rfl
  have mem (t) : z t ∈ Prod.snd '' K := ⟨f t,(hf t).1,rfl⟩
  have d (t) : HasDerivAt z (velocity q.1 q.2.1 q.2.2.1 q.2.2.2.1 (z t)) t := by
    change HasDerivAt z (field (q,z t)) t
    rw [eqf]
    exact (hf t).2.2
  let T := {x | MapClusterPt x atTop z}
  have cp := hc.image continuous_snd
  have sub : T ⊆ Prod.snd '' K := fun _ hx => cp.isClosed.mem_of_mapClusterPt hx
    (Eventually.of_forall mem)
  have inc (x) (hx : x ∈ T) : (q,x) ∈ K := by
    apply (hc.isClosed.preimage (continuous_const.prodMk continuous_id)).mem_of_mapClusterPt hx
    exact Eventually.of_forall fun t => show (q,z t) ∈ K by rw [eqf]; exact (hf t).1
  obtain ⟨x,_,hx⟩ := cp.exists_mapClusterPt_of_frequently
    (show ∀ᶠ t in atTop, z t ∈ Prod.snd '' K from Eventually.of_forall mem).frequently
  suffices invariant q.1 q.2.1 q.2.2.1 q.2.2.2.1 T by
    obtain ⟨y,hy,py⟩ := hit q T this inc
    have c : Continuous (fun x => G (q,x)) := by fun_prop
    obtain ⟨t,ht,nt⟩ := ((show MapClusterPt y atTop z from hy).frequently
      (c.continuousAt.preimage_mem_nhds (lt_mem_nhds py))).and_eventually
        (eventually_ge_atTop 0) |>.exists
    exact ⟨t,nt,by rw [← eqf]; exact ht⟩
  refine ⟨⟨cp.of_isClosed_subset isClosed_setOfPred_clusterPt sub,
    fun _ hy => (nn _ _ (inc _ hy)).2,fun _ hy => (nn _ _ (inc _ hy)).1,?_⟩,x,hx⟩
  intro w hw
  have eq (a : Species) : MapClusterPt a (late Unit) (Function.uncurry (fun _ : Unit => z)) ↔
      MapClusterPt a atTop z := by
    change ClusterPt a (map (z ∘ Prod.snd) (comap Prod.snd atTop : Filter (Unit × ℝ))) ↔ _
    rw [← Filter.map_map,Filter.map_comap_of_surjective (fun t => ⟨((),t),rfl⟩)]
    rfl
  obtain ⟨g,hg,hs,dg⟩ := family_lift _ (smooth_velocity q.1 q.2.1 q.2.2.1 q.2.2.2.1).continuous
    (fun _ : Unit => z) _ cp (fun _ t _ => mem t)
    (fun _ t _ => d t) w ((eq w).mpr hw)
  exact ⟨g,hg,fun t => (eq _).mp (hs t),fun t => hasDerivAt_pi.mpr (dg t)⟩

#print axioms hit_core
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
