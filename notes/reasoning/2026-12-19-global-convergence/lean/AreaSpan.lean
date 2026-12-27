import AreaSeries
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

def cost (k : Nine.Rates) := (k 0+k 7)*max (k 5) (k 8)

theorem cost_series (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    (h : cost k * R < m^2) : series (k,m,R) := by
  refine ⟨⟨hk,hm,hr⟩,?_⟩
  intro E he
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk hm he hr
  refine ⟨x,hx,gain_global hk hm he hr hx ?_⟩
  have r := congrFun (Critical.equilibrium_totals hm x hx.2) 1
  simp [envzCons] at r
  have a : x 4+x 6 ≤ R := by linarith [hx.1 5,hx.1 7]
  apply lt_of_le_of_lt _ h
  unfold cost
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (add_pos (hk 0) (hk 7)).le
  apply le_trans _ (mul_le_mul_of_nonneg_left a (le_max_of_le_left (hk 5).le))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (hx.1 4).le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (hx.1 6).le)

abbrev Span := Nine.Rates × (ℝ × ℝ)
def onSpan (q : Span) := (∀ i, 0 < q.1 i) ∧
  (cost q.1*q.2.2*q.2.1^2 < 1 ∨ series (q.1,q.2.1⁻¹,q.2.2))

theorem open_span : IsOpen {q : Span | onSpan q} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have a : ∀ᶠ q in 𝓝 p, ∀ i, 0 < q.1 i := by
    rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun q : Span => q.1 i) p by fun_prop).eventually
      (lt_mem_nhds (hp.1 i))
  rcases hp.2 with h|h
  · have c : Continuous (fun q : Span => cost q.1*q.2.2*q.2.1^2) := by unfold cost; fun_prop
    filter_upwards [a,c.continuousAt.eventually (gt_mem_nhds h)] with q b d
    exact ⟨b,.inl d⟩
  have nz : p.2.1 ≠ 0 := (inv_pos.mp h.1.2.1).ne'
  have d : ContinuousAt (fun q : Span => (q.1,q.2.1⁻¹,q.2.2)) p := by fun_prop
  filter_upwards [a,d.eventually (open_series.mem_nhds h)] with q b e
  exact ⟨b,.inr e⟩

theorem span_series (hm : 0 < m) (hr : 0 < R) (h : onSpan (k,m⁻¹,R)) :
    series (k,m,R) := by
  rcases h with ⟨hk,a|a⟩
  · apply cost_series hk hm hr
    change cost k * R * (m⁻¹)^2 < 1 at a
    rwa [inv_pow,← div_eq_mul_inv,div_lt_one (pow_pos hm 2)] at a
  simpa using a
/-- A uniform radius on the whole range of positive EnvZ doses, growth
above a floor, and regulator supply below a ceiling. -/
theorem uniform_span {K : Set Nine.Rates} (hc : IsCompact K)
    (hk : ∀ k ∈ K, (∀ i, 0 < k i) ∧ EqualSeven k)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ ε > 0, ∀ k ∈ K, ∀ l : Nine.Rates, dist l k < ε →
      ∀ m R : ℝ, a ≤ m → 0 < R → R ≤ b → series (l,m,R) := by
  let D := Icc (0:ℝ) a⁻¹ ×ˢ Icc (0:ℝ) b
  have dc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have sub : K ×ˢ D ⊆ {q : Span | onSpan q} := by
    rintro ⟨k,t,r⟩ ⟨h,⟨ht,ht'⟩,hr,hr'⟩
    obtain ⟨p,e⟩ := hk k h
    refine ⟨p,?_⟩
    change 0 ≤ t at ht
    change 0 ≤ r at hr
    rcases ht.eq_or_lt with h0|h0
    · left; simp [← h0]
    rcases hr.eq_or_lt with h1|h1
    · left; simp [← h1]
    right
    have hm := inv_pos.mpr h0
    refine ⟨⟨p,hm,h1⟩,?_⟩
    intro E he
    obtain ⟨x,hx⟩ := Growth.equilibrium_exists p hm he h1
    exact ⟨x,hx,center p hm e _ _ _ hx⟩
  obtain ⟨V,W,hv,_,kv,dw,vw⟩ := generalized_tube_lemma hc dc open_span sub
  obtain ⟨ε,he,ball⟩ := hc.exists_thickening_subset_open hv kv
  refine ⟨ε,he,?_⟩
  intro k h l hl m R hm hr hr'
  have hm' := ha.trans_le hm
  have d : (m⁻¹,R) ∈ D :=
    ⟨⟨(inv_pos.mpr hm').le,by simpa only [one_div] using one_div_le_one_div_of_le ha hm⟩,hr.le,hr'⟩
  have lv : l ∈ V := ball (Metric.mem_thickening_iff.mpr ⟨k,h,hl⟩)
  exact span_series hm' hr (vw ⟨lv,dw d⟩)

#print axioms uniform_span

end
end GlobalEnvZ.Area
