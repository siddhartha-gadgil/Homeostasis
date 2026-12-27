import RobustLocal
namespace GlobalEnvZ.Robust
open Nine LeanTheory.CRN LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Set Filter Topology Matrix
open Growth.Jacobian (full)
noncomputable section

variable {p : Params} {x : Species}

theorem nearby_box (p : Params) :
    ∃ K : Set Species, IsCompact K ∧ (∀ z ∈ K, 0 ≤ z) ∧
    ∀ᶠ q in 𝓝 p, ∀ S, core q S → S ⊆ K := by
  let r := p.2.2.1 + p.2.2.2 + 1
  refine ⟨Icc 0 (fun _ => r),isCompact_Icc,fun _ h => h.1,?_⟩
  have c : Continuous (fun t : Params => t.2.2.1+t.2.2.2) := by fun_prop
  have hr : p.2.2.1+p.2.2.2 < r := lt_add_one _
  filter_upwards [c.continuousAt.eventually (gt_mem_nhds hr)] with q hq S hs z hz
  have le := species_bound _ _ _ (hs.totals z hz) (hs.nonneg z hz)
  exact ⟨le.1,fun i => (le.2 i).trans (le_of_lt hq)⟩

theorem compare (hp : valid p) {K : Set Species} (hk : IsCompact K)
    {T ε : ℝ} (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ z : ℝ → Species, (∀ t, 0 ≤ t → z t ∈ K) →
      (∀ t, 0 ≤ t → HasDerivAt z (field q (z t)) t) →
      ∀ y : ℝ → Species, y 0 = z 0 → (∀ t, 0 ≤ t → 0 ≤ y t) →
      (∀ t, 0 ≤ t → HasDerivAt y (field p (y t)) t) →
      dist (z T) (y T) < ε := by
  obtain ⟨D,box⟩ := common_box p.1 p.2.1 p.2.2.1 p.2.2.2 hp.2.1.le K hk
  let B := K ∪ Icc (0:Species) (fun _ => p.2.2.1+D+(p.2.2.2+D))
  have hb : IsCompact B := hk.union isCompact_Icc
  have hv := smooth_velocity p.1 p.2.1 p.2.2.1 p.2.2.2
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := field p) hb (fun a _ => by
      obtain ⟨L,U,hU,hl⟩ := (hv.contDiffAt (x := a)).exists_lipschitzOnWith
      exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hl⟩)
  have cg : Continuous (fun e : ℝ => gronwallBound 0 L e T) := by
    unfold gronwallBound
    split <;> fun_prop
  have zero : gronwallBound 0 L 0 T = 0 := by simp [gronwallBound]
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, gronwallBound 0 L e T < ε :=
    (cg.continuousAt.eventually (gt_mem_nhds (zero.trans_lt he))).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,small,pos⟩ := (ev.and self_mem_nhdsWithin).exists
  have c : Continuous (fun t : Params × Species => dist (field t.1 t.2) (field p t.2)-e) := by
    have co : Continuous (field p) := hv.continuous
    exact (field_cont.dist (co.comp continuous_snd)).sub continuous_const
  have near := uniform_near (x := p) hk _ c (fun a _ => by
    simp only [dist_self,zero_sub]
    exact neg_neg_of_pos pos)
  filter_upwards [near] with q hq z mz dz y hy ny dy
  have d := dist_le_of_approx_trajectories_ODE_of_mem (v := fun _ => field p)
    (s := fun _ => B) (a := 0) (b := T) (f := z) (g := y)
    (f' := fun t => field q (z t)) (g' := fun t => field p (y t))
    (δ := 0) (εf := e) (εg := 0)
    (fun _ _ => hL) (fun t ht => (dz t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (dz t ht.1).hasDerivWithinAt)
    (fun t ht => (sub_neg.mp (hq _ (mz t ht.1))).le) (fun t ht => .inl (mz t ht.1))
    (fun t ht => (dy t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (dy t ht.1).hasDerivWithinAt) (fun t _ => by simp)
    (fun t ht => .inr (box y (hy.symm ▸ mz 0 le_rfl) ny dy t ht.1).1)
    (by rw [hy,dist_self]) T ⟨ht,le_rfl⟩
  rw [add_zero,sub_zero] at d
  exact d.trans_lt small

theorem core_near (hp : valid p)
    (stable : Chemical.Stable p.1 p.2.1 p.2.2.1 p.2.2.2 x)
    {V : Set Species} (hv : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 p, ∀ S, core q S → S ⊆ V := by
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨K,hk,hn,near⟩ := nearby_box p
  obtain ⟨T,ht,att⟩ := stable.2.1 K hk (fun z hz => ⟨hn z hz,
    fun e => (hp.2.1.ne' e).elim⟩) (ε/2) (half_pos he)
  filter_upwards [near,compare hp hk ht (half_pos he)] with q box cmp S hs w hw
  obtain ⟨g,hg,mg,dg⟩ := hs.lift w hw
  let z := fun t => g (t-T)
  have mz (t : ℝ) (_ : 0 ≤ t) : z t ∈ K := box S hs (mg (t-T))
  have dz (t : ℝ) (_ : 0 ≤ t) : HasDerivAt z (field q (z t)) t := by
    simpa [z,field,Function.comp_def] using (dg (t-T)).scomp t ((hasDerivAt_id' t).sub_const T)
  obtain ⟨y,hy,dy,ny,_⟩ := initial_value _ _ _ _ hp.1 hp.2.1.le hp.2.2.1 hp.2.2.2
    (z 0) (hn _ (mz 0 le_rfl))
  have d := cmp z mz dz y hy ny dy
  have a := att y (hy.symm ▸ mz 0 le_rfl) dy T le_rfl
  have e : z T = w := by simp [z,hg]
  rw [e] at d
  apply hsub
  exact Metric.mem_ball.mpr (by linarith only [dist_triangle w (y T) x,d,a])

theorem open_valid : IsOpen {p : Params | valid p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have k : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q.1 i := by
    rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun q : Params => q.1 i) p by fun_prop).eventually
      (lt_mem_nhds (hp.1 i))
  exact k.and (((show ContinuousAt (fun q : Params => q.2.1) p by fun_prop).eventually
    (lt_mem_nhds hp.2.1)).and (((show ContinuousAt (fun q : Params => q.2.2.1) p by fun_prop).eventually
    (lt_mem_nhds hp.2.2.1)).and ((show ContinuousAt (fun q : Params => q.2.2.2) p by fun_prop).eventually
    (lt_mem_nhds hp.2.2.2))))

theorem good_of_isolated (hp : valid p) (h : ∀ S, core p S → S.Subsingleton) : good p := by
  have hs : p.2.1 = 0 → Growth.Y p.1 < p.2.2.2 := fun e => (hp.2.1.ne' e).elim
  obtain ⟨x,hat,tx,nx,wx,vx⟩ := Critical.attractor hp.1 hp.2.2.1 hp.2.2.2 hp.2.1.le hs
    (fun S hS _ => h S hS)
  have hx := Critical.interior hp.1 hp.2.2.1 hp.2.2.2 hp.2.1.le x tx nx wx vx
  have u := Critical.uniform hp.1 hp.2.1.le hp.2.2.1 hp.2.2.2 hs x hat
  refine ⟨x,hx,?_,u,Critical.stable hp.1 hp.2.1.le hp.2.2.1 hp.2.2.2 hs x hat hx tx⟩
  intro y hy dy
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨T,_,hT⟩ := u {y 0} isCompact_singleton (by simpa) ε he
  exact ⟨T,hT y rfl dy⟩

/-- Global stability is open jointly in all eleven reaction rates, dilution
and both prescribed totals throughout the strictly positive parameter domain. -/
theorem open_stability : IsOpen {p : Params | valid p ∧ good p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,x,hx,stable⟩
  obtain ⟨V,hv,small⟩ := small_core hp hx
  filter_upwards [open_valid.mem_nhds hp,small,core_near hp stable hv] with q hq hs hn
  exact ⟨hq,good_of_isolated hq (fun S hc => hs S hc (hn S hc))⟩

#print axioms core_near
#print axioms open_stability

/-- A common perturbation radius on a compact family of stable parameters.
The radius controls simultaneous absolute errors in all fourteen entries. -/
theorem compact_radius {K : Set Params} (hk : IsCompact K)
    (h : ∀ p ∈ K, valid p ∧ good p) :
    ∃ ε > 0, ∀ p ∈ K, ∀ q : Params, dist q p < ε → valid q ∧ good q := by
  have op : IsOpen {z : Params × Params | valid (z.1+z.2) ∧ good (z.1+z.2)} :=
    open_stability.preimage (continuous_fst.add continuous_snd)
  have sub : ({0} : Set Params) ×ˢ K ⊆ {z | valid (z.1+z.2) ∧ good (z.1+z.2)} := by
    rintro ⟨a,b⟩ ⟨(rfl : a = 0),hb⟩
    simpa using h b hb
  obtain ⟨U,V,hu,_,hz,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton hk op sub
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hz (mem_singleton 0)))
  refine ⟨ε,he,?_⟩
  intro p hp q hd
  have a : q-p ∈ U := ball (Metric.mem_ball.mpr (by rwa [dist_zero_right,← dist_eq_norm]))
  simpa only [Set.mem_ofPred_eq,sub_add_cancel] using
    hsub (show (q-p,p) ∈ U ×ˢ V from ⟨a,hv hp⟩)

#print axioms compact_radius

end
end GlobalEnvZ.Robust
