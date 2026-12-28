import NetSlowCoreBoundaryDecision
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem relative_trap (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R p) (tp : envzCons p = ![E,R]) :
    Area.Trap k m E R p := by
  rcases hm.lt_or_eq with e|e
  · exact Area.local_trap hk e hx
  subst m
  obtain ⟨d,hd,c,hc,K,hK,bound⟩ := Growth.Jacobian.balanced_closed_local hk hx
  intro ε he
  refine ⟨min d (ε/(K+1)),by positivity,?_⟩
  intro y h hy
  rw [dist_eq_norm] at hy
  have est (t : ℝ) (ht : 0 ≤ t) :
      ‖y t-p‖^2 ≤ K * Real.exp (-c*t) * ‖y 0-p‖^2 :=
    bound y (t+1) (fun s hs => (h s hs.1).2.2.hasDerivWithinAt)
      (fun s hs => (h s hs.1).2.1.trans tp.symm) (lt_min_iff.mp hy).1 t ⟨ht,by linarith⟩
  constructor
  · apply Metric.tendsto_atTop.mpr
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
  intro t ht
  have h1 := (lt_div_iff₀ (by positivity : 0 < K+1)).mp (lt_min_iff.mp hy).2
  have h2 : Real.exp (-c*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht)
  have h3 := (est t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 hK.le) (sq_nonneg _))
  have h4 : K ≤ (K+1)^2 := by nlinarith
  rw [dist_eq_norm]
  nlinarith only [he,h3,mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖y 0-p‖),
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num : (2:ℕ) ≠ 0)]

theorem core_basin (c : Critical.Core k m E R S) (hp : Area.Trap k m E R p)
    (all : ∀ x ∈ S, x ∈ basin k m E R p) (v : Species) (hv : v ∈ S) : v = p := by
  obtain ⟨g,rfl,mem,dg⟩ := c.lift v hv
  obtain ⟨x,hx,hc⟩ := c.compact.exists_mapClusterPt_of_frequently
    ((Eventually.of_forall (f := atBot) mem).frequently)
  obtain ⟨z,hz,lim,h⟩ := all x hx
  have ho : Orbit k m E R z := h
  by_contra bad
  obtain ⟨δ,hd,trap⟩ := hp _ (dist_pos.mpr bad)
  obtain ⟨t,ht,near⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (lim.eventually (Metric.ball_mem_nhds p hd))).exists
  change dist (z t) p < δ at near
  obtain ⟨d,hpos,follow⟩ := ho.follow ht (sub_pos.mpr near)
  obtain ⟨s,hs,hs'⟩ := ((hc.frequently (Metric.ball_mem_nhds x hpos)).and_eventually
    (eventually_le_atBot (-t))).exists
  let y := fun u => g (u+s)
  have hy : Orbit k m E R y := by
    intro u _
    exact ⟨c.nonneg _ (mem (u+s)),c.totals _ (mem (u+s)),by
      simpa [Function.comp_def,y] using (dg (u+s)).scomp u ((hasDerivAt_id' u).add_const s)⟩
  have e := follow y hy (by simpa only [y,zero_add,hz] using (show dist (g s) x < d from hs))
  have a := trap _ (hy.shift ht) (by
    rw [zero_add]
    linarith [dist_triangle (y t) (z t) p])
  have b := a.2 (-s-t) (by linarith)
  simp [y] at b

#print axioms relative_trap
#print axioms core_basin

theorem steady (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R) :
    ∃ p, Growth.PositiveSteady k m E R p ∧ envzCons p = ![E,R] := by
  rcases hm.eq_or_lt with e|e
  · subst m
    exact Nine.closed_exists_pos hk he (hy rfl)
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk e he hr
  have n : 0 ≤ p := fun i => (hp.1 i).le
  have d (t : ℝ) (_ : 0 ≤ t) : HasDerivAt (fun _ => p) (velocity k m E R p) t := by
    rw [show velocity k m E R p = 0 from funext hp.2]
    exact hasDerivAt_const _ _
  have c := (Flat.cluster_core (z := fun _ => p) e (fun _ _ => n) d).1.1
  exact ⟨p,hp,c.totals p (tendsto_const_nhds.mapClusterPt)⟩

theorem allowed (mem : x ∈ pool E R) (hw : m = 0 → 0 < Critical.W k x) :
    Sensor.admissible m E R x := by
  refine ⟨mem.1,fun z => ⟨mem.2,?_⟩⟩
  by_contra! h
  have a : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun mem.2 0
  have b : x 4 + x 5 + x 6 + x 7 = R := congrFun mem.2 1
  have n (i) : 0 ≤ x i := mem.1 i
  have van (i : Fin 8) (hi : i ≠ 3) (hj : i ≠ 6) : x i = 0 := by
    fin_cases i <;> norm_num at hi <;> norm_num at hj <;> norm_num <;> linarith only [a,b,h.1,h.2,n 0,n 1,n 2,n 4,n 5,n 7]
  have pos := hw z
  simp [Critical.W,van 0 (by decide) (by decide),van 1 (by decide) (by decide),
    van 2 (by decide) (by decide),van 4 (by decide) (by decide),
    van 5 (by decide) (by decide),van 7 (by decide) (by decide)] at pos

#print axioms steady
#print axioms allowed
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
