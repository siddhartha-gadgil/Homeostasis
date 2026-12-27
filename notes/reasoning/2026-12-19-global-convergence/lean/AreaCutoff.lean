import AreaSpan
import WidthGlobal
import ExchangeGlobal
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

abbrev Cutoffs := Nine.Rates × ℝ
def above (q : Cutoffs) := (∀ i, 0 < q.1 i) ∧ 0 < q.2 ∧ ∀ m ≥ q.2, Across q.1 m
def reparam (p : Cutoffs × ℝ × ℝ) : Span := (p.1.1,p.2.1/p.1.2,p.2.2)

theorem lower_cutoff {K : Set Cutoffs} (hc : IsCompact K) (hk : ∀ q ∈ K, above q)
    (b : ℝ) :
    ∃ δ > 0, ∀ q ∈ K, ∀ k : Nine.Rates, dist k q.1 < δ →
      ∀ m R : ℝ, q.2/(1+δ) ≤ m → 0 < R → R ≤ b → series (k,m,R) := by
  let D := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) b
  have dc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  let U := reparam ⁻¹' {q | onSpan q}
  have sub : K ×ˢ D ⊆ interior U := by
    rintro ⟨q,t,r⟩ ⟨h,⟨ht,ht'⟩,hr,hr'⟩
    obtain ⟨p,a,e⟩ := hk q h
    have c : ContinuousAt reparam (q,t,r) := by
      unfold reparam
      fun_prop (disch := exact a.ne')
    apply mem_interior_iff_mem_nhds.mpr
    apply c (open_span.mem_nhds _)
    change 0 ≤ t at ht
    change t ≤ 1 at ht'
    change 0 ≤ r at hr
    refine ⟨p,?_⟩
    rcases ht.eq_or_lt with h0|h0
    · left; simp [reparam,← h0]
    rcases hr.eq_or_lt with h1|h1
    · left; simp [reparam,← h1]
    right
    have hm := inv_pos.mpr (div_pos h0 a)
    have am : q.2 ≤ (t/q.2)⁻¹ := by
      rw [inv_div,le_div_iff₀ h0]
      exact mul_le_of_le_one_right a.le ht'
    refine ⟨⟨p,hm,h1⟩,?_⟩
    intro E he
    obtain ⟨x,hx⟩ := Growth.equilibrium_exists p hm he h1
    exact ⟨x,hx,e _ am _ _ _ hx⟩
  obtain ⟨ε,he,ball⟩ := (hc.prod dc).exists_thickening_subset_open isOpen_interior sub
  refine ⟨ε/2,half_pos he,?_⟩
  intro q h k hl m R hm hr hr'
  have a := (hk q h).2.1
  have w : 0 < 1+ε/2 := by positivity
  have mp := (div_pos a w).trans_le hm
  have r := div_pos a mp
  have rt : q.2/m ≤ 1+ε/2 := (div_le_iff₀ mp).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ w).mp hm)
  have ht : min (q.2/m) 1 ∈ Icc (0:ℝ) 1 :=
    ⟨le_min r.le zero_le_one,min_le_right _ _⟩
  have d : dist (q.2/m) (min (q.2/m) 1) < ε := by
    rw [Real.dist_eq,abs_lt]
    rcases le_total (q.2/m) 1 with f|f
    · rw [min_eq_left f]; constructor <;> linarith
    rw [min_eq_right f]; constructor <;> linarith
  have m0 : ((k,q.2),q.2/m,R) ∈ interior U := by
    apply ball
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(q,min (q.2/m) 1,R),⟨h,ht,hr.le,hr'⟩,?_⟩
    simp only [Prod.dist_eq,max_lt_iff,dist_self]
    exact ⟨⟨by linarith,he⟩,d,he⟩
  have v : onSpan (k,q.2/m/q.2,R) := interior_subset m0
  have eq : q.2/m/q.2 = m⁻¹ := by field_simp
  rw [eq] at v
  exact span_series mp hr v

#print axioms lower_cutoff
theorem width_above {t : ℝ} (h : Width.Test k m t) (ht : 1 ≤ t) : above (k,m) := by
  refine ⟨h.pos,(div_pos (h.pos 2) h.weight).trans_le h.first,?_⟩
  intro u hu
  exact Width.Test.all_totals (k := k) (m := u) ⟨h.pos,h.weight,h.first.trans hu,
    h.last.trans hu,h.pair.trans hu⟩ ht

theorem exchange_above {t : ℝ} (h : Exchange.Bound k m t) : above (k,m) := by
  refine ⟨h.pos,(h.pos 3).trans_le h.off,?_⟩
  intro u hu
  exact Exchange.Bound.all_totals (k := k) (m := u) (t := t) ⟨h.pos,h.nn,h.gap,h.res,
    h.off.trans hu,h.mix.trans hu,h.two.trans hu,h.nine.trans hu,h.joint.trans hu⟩

#print axioms width_above
#print axioms exchange_above

theorem not_span (hm : 0 < m) (hr : 0 < R) (h : ¬series (k,m,R)) :
    ¬onSpan (k,m⁻¹,R) := fun u => h (span_series hm hr u)

/-- A failure below a regulator ceiling would force one at the largest
failing growth rate, with both protein supplies finite and positive. -/
theorem last_failure (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R)
    {b : ℝ} (hb : R ≤ b) (bad : ¬series (k,m,R)) :
    ∃ M r E : ℝ, m ≤ M ∧ 0 < r ∧ r ≤ b ∧ 0 < E ∧ ¬Robust.good (k,M,E,r) ∧
      ∀ n > M, ∀ z : ℝ, 0 < z → z ≤ b → series (k,n,z) := by
  let D := Icc (0:ℝ) m⁻¹ ×ˢ Icc (0:ℝ) b
  let f := fun q : ℝ × ℝ => (k,q)
  let K := D ∩ (f ⁻¹' {p : Span | onSpan p}ᶜ)
  have dc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  have ck : IsCompact K := dc.inter_right (open_span.isClosed_compl.preimage (by unfold f; fun_prop))
  have ne : K.Nonempty := ⟨(m⁻¹,R),⟨⟨(inv_pos.mpr hm).le,le_rfl⟩,hr.le,hb⟩,not_span hm hr bad⟩
  obtain ⟨⟨t,r⟩,⟨⟨⟨ht,ht'⟩,hz,hz'⟩,out⟩,small⟩ :=
    ck.exists_isMinOn ne (continuous_fst.continuousOn)
  change ¬onSpan (k,t,r) at out
  change 0 ≤ t at ht
  change 0 ≤ r at hz
  change t ≤ m⁻¹ at ht'
  have pt : 0 < t := ht.lt_of_ne (fun e => out ⟨hk,Or.inl (by simp [← e])⟩)
  have pr : 0 < r := hz.lt_of_ne (fun e => out ⟨hk,Or.inl (by simp [← e])⟩)
  have mt : m ≤ t⁻¹ := by simpa [one_div] using (one_div_le_one_div_of_le pt ht')
  have ex : ∃ E : ℝ, 0 < E ∧ ¬Robust.good (k,t⁻¹,E,r) := by
    by_contra! h
    exact out ⟨hk,.inr ⟨⟨hk,inv_pos.mpr pt,pr⟩,h⟩⟩
  obtain ⟨E,he,bad'⟩ := ex
  refine ⟨t⁻¹,r,E,mt,pr,hz',he,bad',?_⟩
  intro n hn z hz hzb
  have pn := (inv_pos.mpr pt).trans hn
  have lt : n⁻¹ < t := by simpa [one_div] using one_div_lt_one_div_of_lt (inv_pos.mpr pt) hn
  by_contra h
  have mem : (n⁻¹,z) ∈ K :=
    ⟨⟨⟨(inv_pos.mpr pn).le,lt.le.trans ht'⟩,hz.le,hzb⟩,not_span pn hz h⟩
  exact lt.not_ge (small mem)

#print axioms last_failure

end
end GlobalEnvZ.Area
