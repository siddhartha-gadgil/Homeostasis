import AreaAbundance
import AreaCenter
import LeanTheory.Design.EnvZCopySupply
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

open Critical.Copy.Center (slope linear_global)
abbrev Series := Nine.Rates × ℝ × ℝ
def legal (s : Series) := (∀ i, 0 < s.1 i) ∧ 0 < s.2.1 ∧ 0 < s.2.2
def series (s : Series) := legal s ∧ ∀ E, 0 < E → Robust.good (s.1,s.2.1,E,s.2.2)

def low (s : Series) (t : ℝ) := slope s.1*t < s.2.1*(1-t)
def high (s : Series) (t : ℝ) :=
  let k := s.1
  let m := s.2.1
  let r := s.2.2*(1-t)
  2*(k 0+k 7)*((k 6+k 7+m)*r) < m^2*pmin k m t r ∧
  2*(k 0+k 7)*((k 9+k 10+m)*r) < m^2*amin k m t r

variable {s : Series} {t : ℝ}
theorem low_good (h : legal s) (he : 0 < E) (a : low s (E/(1+E))) :
    Robust.good (s.1,s.2.1,E,s.2.2) := by
  have b : slope s.1 * E ≤ s.2.1 := by
    unfold low at a
    field_simp at a
    linarith
  obtain ⟨x,hx,_,c,d,e⟩ := linear_global h.1 he h.2.2 b
  exact ⟨x,hx,fun y hy => c y hy.1,fun A ha hn => d A ha (fun z hz => (hn z hz).1),by
    intro ε he'
    obtain ⟨r,hr,w⟩ := e ε he'
    exact ⟨r,hr,fun y hy _ => w y hy⟩⟩

theorem high_good (h : legal s) (he : 0 < E) (a : high s (E/(1+E))) :
    Robust.good (s.1,s.2.1,E,s.2.2) := by
  rcases s with ⟨k,m,r⟩
  obtain ⟨hk,hm,hr⟩ := h
  change ∀ i, 0 < k i at hk
  change 0 < m at hm
  change 0 < r at hr
  apply ExistsUnique.exists
  apply abundant hk hm he hr
  · have u := a.1
    simp only [pmin,zmin] at u ⊢
    have c := hk 1
    have d := hk 2
    have f := hk 3
    have g := hk 4
    field_simp at u ⊢
    linarith only [u]
  have u := a.2
  simp only [amin,zmin] at u ⊢
  have c := hk 1
  have d := hk 2
  have f := hk 0
  field_simp at u ⊢
  linarith only [u]
abbrev Point := Series × ℝ
def atDose (q : Point) : Robust.Params := (q.1.1,q.1.2.1,q.2/(1-q.2),q.1.2.2)
def window := {q : Point | low q.1 q.2 ∨ high q.1 q.2 ∨ Robust.good (atDose q)}

theorem left_window (h : legal s) : (s,(0:ℝ)) ∈ interior window := by
  rw [mem_interior_iff_mem_nhds]
  have hk := h.1
  have a := hk 1
  have b := hk 3
  have c := hk 4
  have d := hk 8
  have e := hk 9
  have f := hk 10
  have g := hk 2
  have u := Growth.Y_pos hk
  have cs : ContinuousAt (fun q : Point => slope q.1.1) (s,0) := by
    unfold Critical.Copy.Center.slope Critical.Copy.Center.supply Critical.Copy.Center.gain
    unfold Growth.Y envzACRValue at *
    fun_prop (disch := positivity)
  have cl := cs.mul (continuousAt_snd (p := (s,(0:ℝ))))
  have cr : ContinuousAt (fun q : Point => q.1.2.1*(1-q.2)) (s,0) := by fun_prop
  filter_upwards [cl.eventually_lt cr (by simpa using h.2.1)] with q hq
  exact Or.inl hq

theorem right_window (h : legal s) : (s,(1:ℝ)) ∈ interior window := by
  rw [mem_interior_iff_mem_nhds]
  have a := h.1 0
  have b := h.1 1
  have c := h.1 2
  have d := h.1 3
  have f := h.1 4
  have m := h.2.1
  have w : high s 1 := by
    simp [high,pmin,amin,zmin]
    constructor <;> positivity
  suffices ∀ᶠ q : Point in 𝓝 (s,1), high q.1 q.2 from
    this.mono (fun _ hq => Or.inr (Or.inl hq))
  unfold high
  apply Filter.Eventually.and
  · apply ContinuousAt.eventually_lt _ _ w.1 <;> (try unfold pmin zmin) <;> fun_prop (disch := positivity)
  · apply ContinuousAt.eventually_lt _ _ w.2 <;> (try unfold amin zmin) <;> fun_prop (disch := positivity)

theorem whole_window (h : series s) (ht : t ∈ Icc (0:ℝ) 1) :
    (s,t) ∈ interior window := by
  rcases ht.1.eq_or_lt with e|a
  · subst t; exact left_window h.1
  rcases ht.2.eq_or_lt with e|b
  · subst t; exact right_window h.1
  have he := div_pos a (sub_pos.mpr b)
  have hq : Robust.valid (atDose (s,t)) ∧ Robust.good (atDose (s,t)) :=
    ⟨⟨h.1.1,h.1.2.1,he,h.1.2.2⟩,h.2 _ he⟩
  have c : ContinuousAt atDose (s,t) := by
    unfold atDose
    fun_prop (disch := exact (sub_pos.mpr b).ne')
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [c.eventually (Robust.open_stability.mem_nhds hq)] with q p
  exact Or.inr (Or.inr p.2)

/-- Stability at every positive EnvZ dose is open jointly in the eleven
kinetic constants, growth rate and OmpR supply. -/
theorem open_series : IsOpen {s : Series | series s} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have sub : ({s} : Set Series) ×ˢ Icc (0:ℝ) 1 ⊆ interior window := by
    rintro ⟨p,t⟩ ⟨rfl : p = s,ht⟩
    exact whole_window hs ht
  obtain ⟨V,W,hv,_,sv,tw,vw⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc isOpen_interior sub
  have c : Continuous (fun q : Series => (q.1,q.2.1,(1:ℝ),q.2.2)) := by fun_prop
  have ok : Robust.valid (s.1,s.2.1,1,s.2.2) := ⟨hs.1.1,hs.1.2.1,one_pos,hs.1.2.2⟩
  filter_upwards [hv.mem_nhds (sv (mem_singleton s)),
    c.continuousAt.eventually (Robust.open_valid.mem_nhds ok)] with q hq z
  have v : legal q := ⟨z.1,z.2.1,z.2.2.2⟩
  refine ⟨v,?_⟩
  intro E he
  have a : 0 < 1+E := by positivity
  have b : E/(1+E) ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos he a).le,(div_le_iff₀ a).mpr (by linarith)⟩
  have u : (q,E/(1+E)) ∈ window := interior_subset (vw ⟨hq,tw b⟩)
  rcases u with l|r|g
  · exact low_good v he l
  · exact high_good v he r
  have e : E/(1+E)/(1-E/(1+E)) = E := by
    have h : 0 < 1-E/(1+E) := sub_pos.mpr ((div_lt_iff₀ a).mpr (by linarith))
    field_simp
    ring
  simp only [atDose,e] at g
  exact g

#print axioms open_series

theorem series_radius {K : Set Series} (hk : IsCompact K) (h : ∀ p ∈ K, series p) :
    ∃ ε > 0, ∀ p ∈ K, ∀ q : Series, dist q p < ε → series q := by
  have op : IsOpen {z : Series × Series | series (z.1+z.2)} :=
    open_series.preimage (continuous_fst.add continuous_snd)
  have sub : ({0} : Set Series) ×ˢ K ⊆ {z | series (z.1+z.2)} := by
    rintro ⟨a,b⟩ ⟨(rfl : a = 0),hb⟩
    simpa using h b hb
  obtain ⟨U,V,hu,_,hz,hv,hsub⟩ := generalized_tube_lemma isCompact_singleton hk op sub
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds (hz (mem_singleton 0)))
  refine ⟨ε,he,?_⟩
  intro p hp q hd
  have a : q-p ∈ U := ball (Metric.mem_ball.mpr (by rwa [dist_zero_right,← dist_eq_norm]))
  simpa only [Set.mem_ofPred_eq,sub_add_cancel] using
    hsub (show (q-p,p) ∈ U ×ˢ V from ⟨a,hv hp⟩)

#print axioms series_radius

theorem center_series {K : Set Series} (hk : IsCompact K)
    (h : ∀ p ∈ K, legal p ∧ EqualSeven p.1) :
    ∃ ε > 0, ∀ p ∈ K, ∀ q : Series, dist q p < ε → series q := by
  apply series_radius hk
  intro p hp
  obtain ⟨v,e⟩ := h p hp
  refine ⟨v,?_⟩
  intro E he
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists v.1 v.2.1 he v.2.2
  exact ⟨x,hx,center v.1 v.2.1 e _ _ _ hx⟩

#print axioms center_series

end
end GlobalEnvZ.Area
