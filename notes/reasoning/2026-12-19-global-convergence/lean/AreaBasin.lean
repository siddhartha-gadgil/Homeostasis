import AreaOrbit
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Set Filter Topology
noncomputable section

variable {k : Nine.Rates} {m E R : ℝ} {p : Species} {z y : ℝ → Species}

/-- Local attraction and stability inside the prescribed class. -/
def Trap (k : Nine.Rates) (m E R : ℝ) (p : Species) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y, Orbit k m E R y → dist (y 0) p < δ →
    Tendsto y atTop (𝓝 p) ∧ ∀ t, 0 ≤ t → dist (y t) p < ε

def Returns (k : Nine.Rates) (m E R : ℝ) (p : Species) :=
  ∀ S, Critical.Core k m E R S → (S ∩ closure (basin k m E R p)).Nonempty → p ∈ S

theorem Orbit.approach (h : Orbit k m E R z) (hc : z 0 ∈ closure (basin k m E R p))
    (ret : Returns k m E R p) {δ : ℝ} (hd : 0 < δ) :
    ∃ t, 0 ≤ t ∧ dist (z t) p < δ := by
  obtain ⟨S,hs,hne,lim⟩ := h.omega hc
  have f := (lim p (ret S hs hne)).frequently (Metric.ball_mem_nhds p hd)
  obtain ⟨t,ht,ht'⟩ := (f.and_eventually (eventually_ge_atTop 0)).exists
  exact ⟨t,ht',ht⟩

theorem Orbit.capture (h : Orbit k m E R z) (hp : Trap k m E R p)
    (ret : Returns k m E R p) (hc : z 0 ∈ closure (basin k m E R p)) :
    ∃ δ > 0, ∀ y, Orbit k m E R y → dist (y 0) (z 0) < δ → Tendsto y atTop (𝓝 p) := by
  obtain ⟨d,hd,trap⟩ := hp 1 one_pos
  obtain ⟨t,ht,e⟩ := h.approach hc ret hd
  obtain ⟨δ,hδ,follow⟩ := h.follow ht (sub_pos.mpr e)
  refine ⟨δ,hδ,fun y g hy => ?_⟩
  have a := follow y g hy
  have lim := (trap _ (g.shift ht) (by
    rw [zero_add]
    linarith [dist_triangle (y t) (z t) p])).1
  simpa [Function.comp_def] using lim.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)

theorem full_basin (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (h₀ : p ∈ pool E R) (hp : Trap k m E R p) (ret : Returns k m E R p) :
    pool E R ⊆ basin k m E R p := by
  let B := basin k m E R p
  have hb : p ∈ B := by
    obtain ⟨y,hy,g⟩ := orbit_exists hk hm he hr h₀
    obtain ⟨δ,hd,h⟩ := hp 1 one_pos
    exact ⟨y,hy,(h y g (by simpa [hy] using hd)).1,g⟩
  intro w hw
  by_contra bad
  have cover : pool E R ⊆ closure B ∪ closure (pool E R \ B) := by
    intro x hx
    by_cases h : x ∈ B
    · exact .inl (subset_closure h)
    exact .inr (subset_closure ⟨hx,h⟩)
  obtain ⟨x,hx,hb',hc⟩ := isPreconnected_closed_iff.mp (pool_connected E R) _ _
    isClosed_closure isClosed_closure cover ⟨p,h₀,subset_closure hb⟩
      ⟨w,hw,subset_closure ⟨hw,bad⟩⟩
  obtain ⟨z,rfl,hz⟩ := orbit_exists hk hm he hr hx
  obtain ⟨δ,hδ,h⟩ := hz.capture hp ret hb'
  obtain ⟨u,⟨hu,hn⟩,d⟩ := Metric.mem_closure_iff.mp hc δ hδ
  obtain ⟨y,rfl,hy⟩ := orbit_exists hk hm he hr hu
  exact hn ⟨y,rfl,h y hy (by rwa [dist_comm]),hy⟩

#print axioms full_basin
/-- A bounded whole orbit has a backward accumulation point. Start near that
point far enough in the past to enter a stable neighbourhood before time zero. -/
theorem whole_orbit (hp : Trap k m E R p) (all : pool E R ⊆ basin k m E R p)
    (g : ℝ → Species) (mem : ∀ t, g t ∈ pool E R)
    (dg : ∀ t, HasDerivAt g (velocity k m E R (g t)) t) : g 0 = p := by
  obtain ⟨x,hx,hc⟩ := (pool_compact E R).exists_mapClusterPt_of_frequently
    ((Eventually.of_forall (f := atBot) mem).frequently)
  obtain ⟨z,hz,lim,h⟩ := all hx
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
    exact ⟨(mem _).1,(mem _).2,by
      simpa [Function.comp_def,y] using (dg (u+s)).scomp u ((hasDerivAt_id' u).add_const s)⟩
  have e := follow y hy (by simpa only [y,zero_add,hz] using (show dist (g s) x < d from hs))
  have a := trap _ (hy.shift ht) (by
    rw [zero_add]
    linarith [dist_triangle (y t) (z t) p])
  have b := a.2 (-s-t) (by linarith)
  simp [y] at b

theorem global_attractor (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (h₀ : p ∈ pool E R) (hp : Trap k m E R p) (ret : Returns k m E R p) :
    Critical.Attractor k m E R p := by
  intro S hs _ x hx
  obtain ⟨g,hg,mem,dg⟩ := hs.lift x hx
  exact hg.symm.trans (whole_orbit hp (full_basin hk hm he hr h₀ hp ret) g
    (fun t => ⟨hs.nonneg _ (mem t),hs.totals _ (mem t)⟩) dg)

#print axioms global_attractor

end
end GlobalEnvZ.Area
