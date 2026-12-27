import CrossJoint
namespace GlobalEnvZ.Crossing
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Flat Sensor
variable {z : ℝ → Species} {K : Set Species}

theorem detect (hs : s ≠ 0) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (hc : IsCompact K) (hn : ∀ x ∈ K, 0 ≤ x)
    (x : Species) (hx : x ∈ K) :
    ∃ t ≥ (0:ℝ), ∃ ε > 0, ∃ V ∈ 𝓝 x, ∀ y, Run k m E R y → y 0 ∈ K → y 0 ∈ V →
      ¬Tendsto y atTop (𝓝 p) → ε < signal k p s (y t) := by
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
  obtain ⟨t,nt,ht⟩ := hit hk hm he hp hs run h
  let ε := signal k p s (z t)/2
  have pos := half_pos ht
  obtain ⟨u,pu,cu⟩ := Metric.continuousAt_iff.mp
    ((cont (k := k) (p := p) (s := s)).continuousAt (x := z t)) ε pos
  obtain ⟨δ,hδ,f⟩ := run.follow hm hc kz nt pu
  refine ⟨t,nt,ε,pos,Metric.ball x δ,Metric.ball_mem_nhds _ hδ,?_⟩
  intro y ry ky h0 _
  have l := Metric.mem_ball.mp h0
  rw [← hz] at l
  have w := cu (f _ ry ky l)
  rw [Real.dist_eq,abs_lt] at w
  unfold ε at *
  linarith only [w.1]

theorem samples (hs : s ≠ 0) (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p) (hc : IsCompact K) (hn : ∀ x ∈ K, 0 ≤ x) :
    ∃ T : Finset ℝ, (∀ t ∈ T, 0 ≤ t) ∧ ∃ ε > 0,
      ∀ y, Run k m E R y → y 0 ∈ K → ¬Tendsto y atTop (𝓝 p) →
        ∃ t ∈ T, ε < signal k p s (y t) := by
  classical
  choose t nt e pe V hv hit using detect hs hk hm he hr hp hc hn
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


#print axioms samples
end
end GlobalEnvZ.Crossing
