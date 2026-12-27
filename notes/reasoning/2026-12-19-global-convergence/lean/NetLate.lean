import NetPeak
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Flat Sensor
variable {z : ℝ → Species}

theorem late_flux (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (hs : s ≠ 0) (r : Run k m E R z)
    (bad : ¬ Tendsto z atTop (𝓝 p)) :
    ∃ ε > (0:ℝ), ∃ T : ℝ, ∀ b : ℝ, ∃ t ≥ b, ∀ u ≥ T, ∀ d ∈ Icc 0 m,
      ε+d*(s*(z u 7-p 7)) < s*(net k (z t)-net k p) := by
  obtain ⟨⟨c,ne⟩,_⟩ := cluster_core hm r.nn r.d
  have out : ¬MapClusterPt p atTop z := by
    intro l
    obtain ⟨b,hb,cap⟩ := capture hk hm hp
    obtain ⟨ψ,lim,unb⟩ := l.exists_seq_tendsto
    obtain ⟨i,h1,h2⟩ := ((lim.eventually (Metric.ball_mem_nhds p hb)).and
      (unb.eventually (eventually_ge_atTop 0))).exists
    apply bad
    exact unshift (cap _ (r.shift h2) (by simpa using h1))

  obtain ⟨x,hx,px,mx⟩ := dominates hk hm he hp (of_core c ne) hs out
  let F (v : Species) := s*(net k v-net k p)
  let G (v : Species) := m*(s*(v 7-p 7))
  have cf : Continuous F := by unfold F net; fun_prop
  have cg : Continuous G := by unfold G; fun_prop
  obtain ⟨a,ha,ma⟩ := c.compact.exists_isMaxOn ne cg.continuousOn
  have gap : max 0 (G a) < F x := max_lt px (mx a ha)
  obtain ⟨l,hl,lx⟩ := exists_between gap
  obtain ⟨u,lu,ux⟩ := exists_between lx
  have late : ∀ᶠ t in atTop, G (z t) < l := by
    by_contra! fail
    let K := Icc (0:Species) (fun _ => E+1+(R+1))
    have kc : IsCompact (K ∩ {v | l ≤ G v}) :=
      isCompact_Icc.inter_right (isClosed_le continuous_const cg)
    obtain ⟨y,hy,cy⟩ := kc.exists_mapClusterPt_of_frequently
      ((fail.and_eventually (r.enter hm)).mono (fun _ h => ⟨h.2,h.1⟩))
    exact (not_le.mpr ((ma cy).trans_lt ((le_max_right _ _).trans_lt hl))) hy.2
  obtain ⟨T,hT⟩ := eventually_atTop.mp late
  refine ⟨u-l,sub_pos.mpr lu,T,?_⟩
  intro b
  obtain ⟨ψ,lim,unb⟩ := (show MapClusterPt x atTop z from hx).exists_seq_tendsto
  obtain ⟨i,hi,bi⟩ := (((cf.continuousAt.tendsto.comp lim).eventually (lt_mem_nhds ux)).and
    (unb.eventually (eventually_ge_atTop b))).exists
  refine ⟨ψ i,bi,?_⟩
  intro v hv d hd
  have h : d*(s*(z v 7-p 7)) ≤ l := by
    rcases le_total (s*(z v 7-p 7)) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hd.1 h).trans ((le_max_left _ _).trans hl.le)
    exact (mul_le_mul_of_nonneg_right hd.2 h).trans (hT v hv).le
  change u < s*(net k (z (ψ i))-net k p) at hi
  linarith only [hi,h]

#print axioms late_flux
end
end GlobalEnvZ.Crossing.Net
