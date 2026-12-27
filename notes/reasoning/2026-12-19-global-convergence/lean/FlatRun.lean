import FlatSignal
namespace GlobalEnvZ.Flat
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R y : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

open Sensor
variable {z : ℝ → Species} {K : Set Species}

structure Run (k : Nine.Rates) (m E R : ℝ) (z : ℝ → Species) : Prop where
  nn : ∀ t, 0 ≤ t → 0 ≤ z t
  d : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t

theorem Run.shift (h : Run k m E R z) {s : ℝ} (hs : 0 ≤ s) :
    Run k m E R (fun t => z (t+s)) := by
  refine ⟨fun t ht => h.nn _ (add_nonneg ht hs),?_⟩
  intro t ht
  simpa [Function.comp_def] using (h.d (t+s) (add_nonneg ht hs)).scomp t
    ((hasDerivAt_id' t).add_const s)

theorem Run.follow (h : Run k m E R z) (hm : 0 < m) (hc : IsCompact K) (hz : z 0 ∈ K)
    {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ y, Run k m E R y → y 0 ∈ K →
      dist (y 0) (z 0) < δ → dist (y t) (z t) < ε := by
  obtain ⟨D,box⟩ := common_box k m E R hm.le K hc
  let A := Icc (0:Species) (fun _ => E+D+(R+D))
  have c : IsCompact A := isCompact_Icc
  have hv := smooth_velocity k m E R
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := velocity k m E R) c (fun x _ => by
      obtain ⟨L,U,hU,hl⟩ := (hv.contDiffAt (x := x)).exists_lipschitzOnWith
      exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hl⟩)
  refine ⟨ε / Real.exp (L*t),by positivity,?_⟩
  intro y g hy hd
  have e := dist_le_of_trajectories_ODE_of_mem (v := fun _ => velocity k m E R)
    (s := fun _ => A) (a := 0) (b := t) (f := y) (g := z)
    (fun _ _ => hL) (fun s hs => (g.d s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (g.d s hs.1).hasDerivWithinAt) (fun s hs => (box _ hy g.nn g.d _ hs.1).1)
    (fun s hs => (h.d s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (h.d s hs.1).hasDerivWithinAt) (fun s hs => (box _ hz h.nn h.d _ hs.1).1)
    le_rfl t ⟨ht,le_rfl⟩
  rw [sub_zero] at e
  exact e.trans_lt ((lt_div_iff₀ (Real.exp_pos _)).mp hd)

theorem unshift {s : ℝ} (h : Tendsto (fun t => z (t+s)) atTop (𝓝 p)) :
    Tendsto z atTop (𝓝 p) := by
  simpa [Function.comp_def] using h.comp (tendsto_atTop_add_const_right _ (-s) tendsto_id)

theorem capture (hk : ∀ i, 0 < k i) (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p) :
    ∃ d > 0, ∀ z, Run k m E R z → dist (z 0) p < d → Tendsto z atTop (𝓝 p) := by
  obtain ⟨d,hd,c,hc,K,hK,bound⟩ := Growth.Jacobian.balanced_growing_local hk hm hp
  refine ⟨d,hd,?_⟩
  intro y h hy
  rw [dist_eq_norm] at hy
  have est (t : ℝ) (ht : 0 ≤ t) :
      ‖y t-p‖^2 ≤ K * Real.exp (-c*t) * ‖y 0-p‖^2 :=
    bound y (t+1) (fun s hs => (h.d s hs.1).hasDerivWithinAt)
      hy t ⟨ht,by linarith⟩
  apply Metric.tendsto_atTop.mpr
  intro r hr
  have lim := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hc)).const_mul K).mul_const (‖y 0-p‖^2)
  rw [mul_zero,zero_mul] at lim
  obtain ⟨T,hT⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (pow_pos hr 2)))
  refine ⟨max T 0,fun t ht => ?_⟩
  have a := hT t ((le_max_left _ _).trans ht)
  change K * Real.exp (-(c*t)) * ‖y 0-p‖^2 < r^2 at a
  rw [← neg_mul] at a
  rw [dist_eq_norm]
  nlinarith only [hr,(est t ((le_max_right _ _).trans ht)).trans_lt a]

theorem Observer.detect (o : Observer) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (hc : IsCompact K) (hn : ∀ x ∈ K, 0 ≤ x)
    (x : Species) (hx : x ∈ K) :
    ∃ t ≥ (0:ℝ), ∃ ε > 0, ∃ V ∈ 𝓝 x, ∀ y, Run k m E R y → y 0 ∈ K → y 0 ∈ V →
      ¬Tendsto y atTop (𝓝 p) → ε < dist (o.read (y t)) (o.read (y 0)) := by
  obtain ⟨z,hz,d,n,_⟩ := initial_value k m E R hk hm.le he hr x (hn x hx)
  have run : Run k m E R z := ⟨n,d⟩
  have kz : z 0 ∈ K := hz.symm ▸ hx
  by_cases h : Tendsto z atTop (𝓝 p)
  · obtain ⟨a,ha,trap⟩ := capture hk hm hp
    obtain ⟨t,ht,nt⟩ := ((h.eventually (Metric.ball_mem_nhds _ (half_pos ha))).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨δ,pos,f⟩ := run.follow hm hc kz nt (half_pos ha)
    refine ⟨t,nt,1,one_pos,Metric.ball x δ,Metric.ball_mem_nhds _ pos,?_⟩
    intro y ry ky h0 bad
    apply False.elim
    apply bad
    apply unshift (s := t)
    apply trap _ (ry.shift nt)
    have v := f y ry ky (by rw [hz]; exact h0)
    have w := ht
    simp only [zero_add]
    linarith only [v,w,dist_triangle (y t) (z t) p]
  have ex : ∃ t, 0 ≤ t ∧ 0 < dist (o.read (z t)) (o.read (z 0)) := by
    by_contra! no
    apply h
    apply (o.output_limit hk hm he hr hp (n _ le_rfl) d (y := o.read (z 0)) _).1
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (dist_eq_zero.mp (le_antisymm (no t ht) dist_nonneg)).symm
  obtain ⟨t,nt,ht⟩ := ex
  let ε := dist (o.read (z t)) (o.read (z 0))/3
  have pos : 0 < ε := by unfold ε; positivity
  obtain ⟨u,pu,cu⟩ := Metric.continuousAt_iff.mp (o.continuous.continuousAt (x := z t)) ε pos
  obtain ⟨v,pv,cv⟩ := Metric.continuousAt_iff.mp (o.continuous.continuousAt (x := z 0)) ε pos
  obtain ⟨δ,hδ,f⟩ := run.follow hm hc kz nt pu
  refine ⟨t,nt,ε,pos,Metric.ball x (min δ v),Metric.ball_mem_nhds _ (lt_min hδ pv),?_⟩
  intro y ry ky h0 _
  obtain ⟨l,r⟩ := lt_min_iff.mp (Metric.mem_ball.mp h0)
  rw [← hz] at l r
  have v := cu (f _ ry ky l)
  have w := cv r
  have a := dist_triangle (o.read (z t)) (o.read (y t)) (o.read (z 0))
  rw [dist_comm (o.read (z t)) (o.read (y t))] at a
  unfold ε at *
  linarith only [v,w,a,dist_triangle (o.read (y t)) (o.read (y 0)) (o.read (z 0))]

theorem Observer.samples (o : Observer) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (hc : IsCompact K) (hn : ∀ x ∈ K, 0 ≤ x) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > 0,
      ∀ y, Run k m E R y → y 0 ∈ K → ¬Tendsto y atTop (𝓝 p) →
        ∃ t ∈ T, ε < dist (o.read (y t)) (o.read (y 0)) := by
  classical
  choose t nt e pe V hv hit using o.detect hk hm he hr hp hc hn
  obtain ⟨I,cover⟩ := hc.elim_nhds_subcover' V hv
  let τ := fun q : K => t q q.property
  let r := fun q : K => e q q.property
  have ex : ∃ ε > 0, ∀ q ∈ I, ε ≤ r q := by
    by_cases a : I.Nonempty
    · obtain ⟨q,_,min⟩ := I.exists_min_image r a
      exact ⟨r q,pe _ _,min⟩
    exact ⟨1,one_pos,fun q h => (a ⟨q,h⟩).elim⟩
  obtain ⟨ε,hε,low⟩ := ex
  refine ⟨I.image τ,?_,ε,hε,?_⟩
  · intro s hs
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hs
    exact nt q q.property
  intro y ry ky bad
  obtain ⟨q,h⟩ := mem_iUnion.mp (cover ky)
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  exact ⟨τ q,Finset.mem_image_of_mem τ i,
    (low q i).trans_lt (hit q q.property y ry ky hi bad)⟩

#print axioms Observer.samples

theorem Run.enter (h : Run k m E R z) (hm : 0 < m) :
    ∀ᶠ s in atTop, z s ∈ Icc (0:Species) (fun _ => E+1+(R+1)) := by
  obtain ⟨D,box⟩ := common_box k m E R hm.le {z 0} isCompact_singleton
  have lim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)).const_mul D
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds one_pos),eventually_ge_atTop 0] with s hs ns
  have u (i) := (box z rfl h.nn h.d s ns).2 i
  have a := (le_abs_self _).trans_lt ((u 0).trans_lt hs)
  have b := (le_abs_self _).trans_lt ((u 1).trans_lt hs)
  simp at a b
  have eq : envzCons (z s) = ![envzCons (z s) 0,envzCons (z s) 1] := by
    ext i; fin_cases i <;> rfl
  have l := species_bound _ _ _ eq (h.nn _ ns)
  exact ⟨h.nn _ ns,fun i => (l.2 i).trans (add_le_add (by linarith) (by linarith))⟩

/-- A finite set of time offsets detects every sustained failure, at
every sufficiently late starting time. The offsets and tolerance are
common to all initial states. The entry time may vary. -/
theorem Observer.late_samples (o : Observer) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > 0, ∀ z : ℝ → Species, 0 ≤ z 0 →
      (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ᶠ s in atTop, (Tendsto z atTop (𝓝 p) ↔
        ∀ t ∈ T, dist (o.read (z (s+t))) (o.read (z s)) ≤ ε) := by
  obtain ⟨T,nt,ε,pe,test⟩ := o.samples hk hm he hr hp
    (isCompact_Icc (a := (0:Species)) (b := fun _ => E+1+(R+1))) (fun _ h => h.1)
  refine ⟨T,nt,ε,pe,?_⟩
  intro z hz hd
  obtain ⟨w,_,_,nw,uniq⟩ := initial_value k m E R hk hm.le he hr _ hz
  have run : Run k m E R z := ⟨fun t ht => by rw [uniq z rfl hd ht]; exact nw _ ht,hd⟩
  by_cases lim : Tendsto z atTop (𝓝 p)
  · obtain ⟨S,hs⟩ := Metric.tendsto_atTop.mp (o.continuous.continuousAt.tendsto.comp lim) (ε/2) (half_pos pe)
    filter_upwards [eventually_ge_atTop S] with s l
    refine iff_of_true lim ?_
    intro t ht
    have a : dist (o.read (z s)) (o.read p) < _ := hs s l
    have b : dist (o.read (z (s+t))) (o.read p) < _ := hs _ (l.trans (le_add_of_nonneg_right (nt t ht)))
    linarith only [a,b,dist_triangle_right (o.read (z (s+t))) (o.read (z s)) (o.read p)]
  filter_upwards [run.enter hm,eventually_ge_atTop 0] with s hs ns
  refine iff_of_false lim ?_
  intro quiet
  obtain ⟨t,ht,hit⟩ := test _ (run.shift ns) (by simpa using hs)
    (fun u => lim (unshift u))
  exact hit.not_ge (by simpa [add_comm] using quiet t ht)

#print axioms Observer.late_samples

theorem samples (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (hc : IsCompact K) (hn : ∀ x ∈ K, 0 ≤ x) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > 0,
      ∀ y, Run k m E R y → y 0 ∈ K → ¬Tendsto y atTop (𝓝 p) →
        ∃ t ∈ T, ε < dist (y t 6) (y 0 6) :=
  Observer.samples free hk hm he hr hp hc hn

theorem total_samples (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (hc : IsCompact K) (hn : ∀ x ∈ K, 0 ≤ x) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > 0,
      ∀ y, Run k m E R y → y 0 ∈ K → ¬Tendsto y atTop (𝓝 p) →
        ∃ t ∈ T, ε < dist (Total.output (y t)) (Total.output (y 0)) :=
  Observer.samples total hk hm he hr hp hc hn

theorem late_samples (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > 0, ∀ z : ℝ → Species, 0 ≤ z 0 →
      (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ᶠ s in atTop, (Tendsto z atTop (𝓝 p) ↔
        ∀ t ∈ T, dist (z (s+t) 6) (z s 6) ≤ ε) :=
  Observer.late_samples free hk hm he hr hp

theorem total_late_samples (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > 0, ∀ z : ℝ → Species, 0 ≤ z 0 →
      (∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) →
      ∀ᶠ s in atTop, (Tendsto z atTop (𝓝 p) ↔
        ∀ t ∈ T, dist (Total.output (z (s+t))) (Total.output (z s)) ≤ ε) :=
  Observer.late_samples total hk hm he hr hp

#print axioms samples
#print axioms late_samples
#print axioms total_late_samples
end
end GlobalEnvZ.Flat
