import FlatOutput
namespace GlobalEnvZ.Flat
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

open Sensor LeanTheory.LimitPaths

theorem cluster_core (hm : 0 < m) {z : ℝ → Species}
    (hn : ∀ t, 0 ≤ t → 0 ≤ z t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) :
    let T := {x | MapClusterPt x atTop z}
    invariant k m E R T ∧ (∀ x, (∀ w ∈ T, w = x) → Tendsto z atTop (𝓝 x)) := by
  obtain ⟨D,box⟩ := common_box k m E R hm.le {z 0} isCompact_singleton
  let K := Icc (0:Species) (fun _ => E+D+(R+D))
  have kc : IsCompact K := isCompact_Icc
  have mem (t) (ht : 0 ≤ t) : z t ∈ K := (box _ rfl hn hd t ht).1
  have late' := (eventually_ge_atTop 0).mono mem
  let T := {x | MapClusterPt x atTop z}
  have sub : T ⊆ K := fun _ hx => kc.isClosed.mem_of_mapClusterPt hx late'
  obtain ⟨x,_,hx⟩ := kc.exists_mapClusterPt_of_frequently late'.frequently
  refine ⟨⟨⟨kc.of_isClosed_subset isClosed_setOfPred_clusterPt sub,?_,
    fun _ hw => (sub hw).1,?_⟩,x,hx⟩,
    fun p hp => kc.tendsto_nhds_of_unique_mapClusterPt late' (fun w _ hw => hp w hw)⟩
  · intro w hw
    funext i
    have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)).const_mul D
    rw [mul_zero] at lim
    have c : Continuous (fun v => |envzCons v i - ![E,R] i|) :=
      (((continuous_apply i).comp envzCons.continuous_of_finiteDimensional).sub
        continuous_const).abs
    obtain ⟨ψ,hψ,hψ'⟩ := (show MapClusterPt w atTop z from hw).exists_seq_tendsto
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    apply le_of_tendsto_of_tendsto (c.continuousAt.tendsto.comp hψ) (lim.comp hψ')
    filter_upwards [hψ'.eventually (eventually_ge_atTop 0)] with j hj
    exact (box _ rfl hn hd _ hj).2 i
  intro w hw
  have eq (a : Species) : MapClusterPt a (late Unit) (Function.uncurry (fun _ : Unit => z)) ↔
      MapClusterPt a atTop z := by
    change ClusterPt a (map (z ∘ Prod.snd) (comap Prod.snd atTop : Filter (Unit × ℝ))) ↔ _
    rw [← Filter.map_map,Filter.map_comap_of_surjective (fun t => ⟨((),t),rfl⟩)]
    rfl
  obtain ⟨g,hg,hs,dg⟩ := family_lift _ (smooth_velocity k m E R).continuous
    (fun _ : Unit => z) _ kc (fun _ => mem) (fun _ => hd) w ((eq w).mpr hw)
  exact ⟨g,hg,fun t => (eq _).mp (hs t),fun t => hasDerivAt_pi.mpr (dg t)⟩

theorem output_limit (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {z : ℝ → Species} (hz : 0 ≤ z 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t)
    (hy : Tendsto (fun t => z t 6) atTop (𝓝 y)) :
    Tendsto z atTop (𝓝 p) ∧ y = p 6 := by
  obtain ⟨w,_,_,nw,uniq⟩ := initial_value k m E R hk hm.le he hr _ hz
  have hn (t) (ht : 0 ≤ t) : 0 ≤ z t := by rw [uniq z rfl hd ht]; exact nw _ ht
  obtain ⟨⟨c,ne⟩,lim⟩ := cluster_core hm hn hd
  have f : ∀ x ∈ {x | MapClusterPt x atTop z}, x 6 = y := by
    intro x hx
    obtain ⟨ψ,hψ,hψ'⟩ := (show MapClusterPt x atTop z from hx).exists_seq_tendsto
    exact tendsto_nhds_unique ((continuous_apply 6).continuousAt.tendsto.comp hψ) (hy.comp hψ')
  have one := constant (of_core c ne) hk hm he f
  obtain ⟨x,hx⟩ := ne
  obtain ⟨g,hg,mg,dg⟩ := c.lift x hx
  have eq : g = fun _ => x := funext fun t => one (mg t) hx
  have d := dg 0
  rw [hg,eq] at d
  have e := Critical.interior hk he hr hm.le x (c.totals x hx) (c.nonneg x hx)
    (fun h => (hm.ne' h).elim) (d.unique (hasDerivAt_const _ _))
  have xp := (Growth.unique_equilibrium hk hm he hr).unique e hp
  rw [xp] at hx
  exact ⟨lim p (fun _ h => one h hx),(f p hx).symm⟩

#print axioms output_limit
theorem slow_output (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) {z : ℝ → Species} (hz : 0 ≤ z 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) :
    Tendsto (fun t => velocity k m E R (z t) 6) atTop (𝓝 0) ↔ Tendsto z atTop (𝓝 p) := by
  have cont : Continuous (fun v => velocity k m E R v 6) :=
    (continuous_apply 6).comp (smooth_velocity k m E R).continuous
  constructor
  · intro h
    obtain ⟨w,_,_,nw,uniq⟩ := initial_value k m E R hk hm.le he hr _ hz
    have hn (t) (ht : 0 ≤ t) : 0 ≤ z t := by rw [uniq z rfl hd ht]; exact nw _ ht
    obtain ⟨⟨c,ne⟩,lim⟩ := cluster_core hm hn hd
    have f : ∀ x ∈ {x | MapClusterPt x atTop z}, velocity k m E R x 6 = 0 := by
      intro x hx
      obtain ⟨ψ,hψ,hψ'⟩ := (show MapClusterPt x atTop z from hx).exists_seq_tendsto
      exact tendsto_nhds_unique (cont.continuousAt.tendsto.comp hψ) (h.comp hψ')
    have flat : ∀ x ∈ {x | MapClusterPt x atTop z}, x 6 = p 6 := by
      intro x hx
      obtain ⟨g,hg,mg,dg⟩ := c.lift x hx
      have d (t : ℝ) : HasDerivAt (fun u => g u 6) 0 t := by
        simpa only [f _ (mg t)] using hasDerivAt_pi.mp (dg t) 6
      have eq : (fun t => g t 6) = fun _ => x 6 := by
        funext t
        rw [← hg]
        exact is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt)
          (fun u => (d u).deriv) t 0
      exact (output_limit hk hm he hr hp (c.nonneg _ (mg 0)) (fun t _ => dg t)
        (show Tendsto (fun t => g t 6) atTop (𝓝 (x 6)) by rw [eq]; exact tendsto_const_nhds)).2
    have one := constant (of_core c ne) hk hm he flat
    obtain ⟨x,hx⟩ := ne
    have l := lim x (fun _ hw => one hw hx)
    exact (output_limit hk hm he hr hp hz hd ((continuous_apply 6).continuousAt.tendsto.comp l)).1
  intro h
  have e : velocity k m E R p 6 = 0 := hp.2 6
  simpa only [Function.comp_def,e] using cont.continuousAt.tendsto.comp h

#print axioms slow_output

end
end GlobalEnvZ.Flat
