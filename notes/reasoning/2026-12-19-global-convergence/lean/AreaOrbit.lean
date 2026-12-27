import AreaContact
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Set Filter Topology
noncomputable section

variable {k : Nine.Rates} {m E R : ℝ} {p : Species} {z y : ℝ → Species}

def pool (E R : ℝ) : Set Species := {x | 0 ≤ x ∧ envzCons x = ![E,R]}

theorem pool_compact (E R : ℝ) : IsCompact (pool E R) := by
  have c : IsClosed (pool E R) := isClosed_Ici.inter
    (isClosed_eq envzCons.continuous_of_finiteDimensional continuous_const)
  exact (isCompact_Icc (a := (0:Species)) (b := fun _ => E+R)).of_isClosed_subset c
    (fun x h => species_bound E R x h.2 h.1)

theorem pool_connected (E R : ℝ) : IsPreconnected (pool E R) := by
  suffices Convex ℝ (pool E R) from this.isPreconnected
  intro x hx y hy a b ha hb hab
  exact ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1),
    by rw [map_add,map_smul,map_smul,hx.2,hy.2,← add_smul,hab,one_smul]⟩

def Orbit (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) : Prop :=
  ∀ t, 0 ≤ t → 0 ≤ z t ∧ envzCons (z t) = ![E,R] ∧
    HasDerivAt z (velocity k m E R (z t)) t

theorem orbit_exists (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    {x : Species} (hx : x ∈ pool E R) : ∃ z, z 0 = x ∧ Orbit k m E R z := by
  obtain ⟨z,hz,d,n,_⟩ := initial_value k m E R hk hm he hr x hx.1
  refine ⟨z,hz,fun t ht => ⟨n t ht,?_,d t ht⟩⟩
  funext i
  rw [finite_totals k m E R z t ht (fun s hs => d s hs.1) i,hz,hx.2]
  simp

theorem Orbit.mem (h : Orbit k m E R z) (t : ℝ) (ht : 0 ≤ t) : z t ∈ pool E R :=
  ⟨(h t ht).1,(h t ht).2.1⟩

theorem Orbit.shift (h : Orbit k m E R z) {s : ℝ} (hs : 0 ≤ s) :
    Orbit k m E R (fun t => z (t+s)) := by
  intro t ht
  obtain ⟨n,e,d⟩ := h (t+s) (add_nonneg ht hs)
  exact ⟨n,e,by simpa [Function.comp_def] using d.scomp t ((hasDerivAt_id' t).add_const s)⟩

theorem Orbit.follow (h : Orbit k m E R z) {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ y, Orbit k m E R y → dist (y 0) (z 0) < δ → dist (y t) (z t) < ε := by
  have hv := smooth_velocity k m E R
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := velocity k m E R) (pool_compact E R) (fun x _ => by
      obtain ⟨L,U,hU,hl⟩ := (hv.contDiffAt (x := x)).exists_lipschitzOnWith
      exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hl⟩)
  refine ⟨ε / Real.exp (L*t),by positivity,?_⟩
  intro y g hd
  have e := dist_le_of_trajectories_ODE_of_mem (v := fun _ => velocity k m E R)
    (s := fun _ => pool E R) (a := 0) (b := t) (f := y) (g := z)
    (fun _ _ => hL) (fun s hs => (g s hs.1).2.2.continuousAt.continuousWithinAt)
    (fun s hs => (g s hs.1).2.2.hasDerivWithinAt) (fun s hs => g.mem _ hs.1)
    (fun s hs => (h s hs.1).2.2.continuousAt.continuousWithinAt)
    (fun s hs => (h s hs.1).2.2.hasDerivWithinAt) (fun s hs => h.mem _ hs.1)
    le_rfl t ⟨ht,le_rfl⟩
  rw [sub_zero] at e
  exact e.trans_lt ((lt_div_iff₀ (Real.exp_pos _)).mp hd)

theorem Orbit.preserve (h : Orbit k m E R z) (hc : z 0 ∈ closure (basin k m E R p))
    (t : ℝ) (ht : 0 ≤ t) : z t ∈ closure (basin k m E R p) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨δ,hd,hf⟩ := h.follow ht he
  obtain ⟨x,⟨y,rfl,lim,g⟩,hy⟩ := Metric.mem_closure_iff.mp hc δ hd
  refine ⟨y t,⟨fun s => y (s+t),by simp,lim.comp (tendsto_atTop_add_const_right _ t tendsto_id),
    Orbit.shift g ht⟩,?_⟩
  rw [dist_comm] at hy ⊢
  exact hf y g hy

open LeanTheory.LimitPaths

theorem Orbit.omega (h : Orbit k m E R z) (hc : z 0 ∈ closure (basin k m E R p)) :
    ∃ S, Critical.Core k m E R S ∧ (S ∩ closure (basin k m E R p)).Nonempty ∧
      ∀ x ∈ S, MapClusterPt x atTop z := by
  let S := {x | MapClusterPt x atTop z}
  have late_mem : ∀ᶠ t in atTop, z t ∈ pool E R :=
    (eventually_ge_atTop 0).mono (fun t ht => h.mem t ht)
  have sub : S ⊆ pool E R := fun _ hx =>
    (pool_compact E R).isClosed.mem_of_mapClusterPt hx late_mem
  obtain ⟨x,_,hx⟩ := (pool_compact E R).exists_mapClusterPt_of_frequently late_mem.frequently
  refine ⟨S,⟨(pool_compact E R).of_isClosed_subset isClosed_setOfPred_clusterPt sub,
    fun _ hy => (sub hy).2,fun _ hy => (sub hy).1,?_⟩,⟨x,hx,?_⟩,fun _ hy => hy⟩
  · intro w hw
    have eq (a : Species) : MapClusterPt a (late Unit) (Function.uncurry (fun _ : Unit => z)) ↔
        MapClusterPt a atTop z := by
      change ClusterPt a (map (z ∘ Prod.snd) (comap Prod.snd atTop : Filter (Unit × ℝ))) ↔ _
      rw [← Filter.map_map,Filter.map_comap_of_surjective (fun t => ⟨((),t),rfl⟩)]
      rfl
    obtain ⟨g,hg,hs,dg⟩ := family_lift _ (smooth_velocity k m E R).continuous
      (fun _ : Unit => z) _ (pool_compact E R) (fun _ => h.mem)
      (fun _ t ht => (h t ht).2.2) w ((eq w).mpr hw)
    exact ⟨g,hg,fun t => (eq _).mp (hs t),fun t => hasDerivAt_pi.mpr (dg t)⟩
  · exact isClosed_closure.mem_of_mapClusterPt hx
      ((eventually_ge_atTop 0).mono fun t ht => h.preserve hc t ht)

#print axioms Orbit.omega

end
end GlobalEnvZ.Area
