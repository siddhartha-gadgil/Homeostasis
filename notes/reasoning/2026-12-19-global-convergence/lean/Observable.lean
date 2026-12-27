import OmegaLimit
import TauCeti.Topology.MapClusterPt
import Mathlib.Topology.Order.Compact
namespace GlobalEnvZ
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Set Topology

variable {k : Fin 11 → ℝ} {m E R : ℝ} {y : ℝ → Fin 8 → ℝ}
/-- Every accumulation value of a continuous observable occurs at a cluster point. -/
theorem observable_interval (hm : 0 ≤ m) (hn : ∀ t, 0 ≤ t → 0 ≤ y t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t)
    {g : (Fin 8 → ℝ) → ℝ} (hg : Continuous g) :
    ∃ a b : ℝ, a ≤ b ∧ {v | MapClusterPt v atTop (g ∘ y)} = Icc a b ∧
      g '' {x | MapClusterPt x atTop y} = Icc a b := by
  obtain ⟨D,hD⟩ := Sensor.common_box k m E R hm {y 0} isCompact_singleton
  let K : Set (Fin 8 → ℝ) := Icc 0 (fun _ => E + D + (R + D))
  have hc : IsCompact K := isCompact_Icc
  have hev : ∀ᶠ t in atTop, y t ∈ K :=
    (eventually_ge_atTop 0).mono fun t ht => (hD y rfl hn hd t ht).1
  let S := {x | MapClusterPt x atTop y}
  have hs : IsCompact S :=
    hc.of_isClosed_subset isClosed_setOfPred_clusterPt
      (fun _ hx => hc.isClosed.mem_of_mapClusterPt hx hev)
  have conn := (omega_alternative hm hn hd).1.image g hg.continuousOn
  have hi := eq_Icc_of_connected_compact conn (hs.image hg)
  have hne := conn.nonempty
  rw [hi] at hne
  refine ⟨_,_,nonempty_Icc.mp hne,?_,hi⟩
  rw [← hi]
  ext z
  constructor
  · intro hz
    obtain ⟨w,_,hw,rfl⟩ := hc.exists_mapClusterPt_of_comp hev hg.continuousOn hz
    exact ⟨w,hw,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact MapClusterPt.continuousAt_comp hg.continuousAt hw

/-- A nonconvergent trajectory revisits every interior level of a nontrivial
concentration interval arbitrarily late, for at least one species. -/
theorem repeated_levels (hm : 0 ≤ m) (hn : ∀ t, 0 ≤ t → 0 ≤ y t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t)
    (h : ¬ ∃ x, Tendsto y atTop (𝓝 x)) :
    ∃ (i : Fin 8) (a b : ℝ), a < b ∧
      (∀ v ∈ Icc a b, ∃ x, MapClusterPt x atTop y ∧ x i = v) ∧
      ∀ v ∈ Ioo a b, ∀ T : ℝ, ∃ t > T, y t i = v := by
  have hu := (omega_alternative hm hn hd).2.resolve_left h
  obtain ⟨x,hx,z,hz,ne⟩ := Set.not_subsingleton_iff.mp
    (fun he => hu he.countable)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  let g := fun w : Fin 8 → ℝ => w i
  obtain ⟨a,b,hab,H,G⟩ := observable_interval hm hn hd (show Continuous g by unfold g; fun_prop)
  have lift (v : ℝ) (hv : v ∈ Icc a b) : ∃ w, MapClusterPt w atTop y ∧ w i = v :=
    show v ∈ g '' {w | MapClusterPt w atTop y} from G.symm ▸ hv
  refine ⟨i,a,b,hab.lt_of_ne ?_,lift,?_⟩
  · rintro rfl
    have ha : x i ∈ Icc a a := G ▸ (show g x ∈ g '' _ from ⟨x,hx,rfl⟩)
    have hb : z i ∈ Icc a a := G ▸ (show g z ∈ g '' _ from ⟨z,hz,rfl⟩)
    simp at ha hb
    exact hi (ha.trans hb.symm)
  · intro v hv T
    have ha : MapClusterPt a atTop (g ∘ y) := Set.ext_iff.mp H _ |>.mpr (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
    have hb : MapClusterPt b atTop (g ∘ y) := Set.ext_iff.mp H _ |>.mpr (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
    obtain ⟨s,hs,hs'⟩ := (ha.frequently (gt_mem_nhds hv.1) |>.and_eventually
      (eventually_gt_atTop (max T 0))).exists
    obtain ⟨u,hu,hu'⟩ := (hb.frequently (lt_mem_nhds hv.2) |>.and_eventually
      (eventually_ge_atTop s)).exists
    have hc : ContinuousOn (g ∘ y) (Icc s u) := by
      apply (show Continuous g by unfold g; fun_prop).comp_continuousOn
      exact fun t ht => (hd t (((le_max_right T 0).trans hs'.le).trans ht.1)).continuousAt.continuousWithinAt
    obtain ⟨t,ht,eq⟩ := intermediate_value_Icc hu' hc (show v ∈ Icc _ _ from ⟨hs.le,hu.le⟩)
    exact ⟨t,lt_of_lt_of_le ((le_max_left T 0).trans_lt hs') ht.1,eq⟩

#print axioms observable_interval
#print axioms repeated_levels
end GlobalEnvZ
