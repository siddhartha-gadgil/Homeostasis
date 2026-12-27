import NetFibre
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory

theorem active {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
    {g : pool E R → ℝ} (cg : Continuous g) (ng : ∀ x, 0 ≤ g x) :
    0 < (∫ x, g x ∂μ) ↔ ∃ x ∈ μ.support, g x ≠ 0 := by
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  constructor
  · intro h
    by_contra! bad
    apply h.ne'
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact bad x hx
  rintro ⟨x,hx,l⟩
  apply lt_of_le_of_ne (integral_nonneg ng)
  intro h
  have e := (integral_eq_zero_iff_of_nonneg ng
    (cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h.symm
  exact l (Measure.support_subset_of_isClosed (isClosed_eq cg continuous_const) e hx)

theorem overlap (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) :
    ¬ Robust.good (k,m,E,R) ↔
      ∃ μ : Measure (pool E R), IsProbabilityMeasure μ ∧ Stationary k m μ ∧
        ∃ x ∈ μ.support, ∃ y ∈ μ.support, V x.val = V y.val ∧
          speed k m x.val < 0 ∧ 0 < speed k m y.val := by
  let g := fun x : pool E R => speed k m x.val
  have cg : Continuous g := (show Continuous (speed k m) by unfold speed net V; fun_prop).comp
    continuous_subtypeVal
  rw [failure hk hm he hr]
  constructor
  · rintro ⟨δ,pd,μ,pr,st,e⟩
    have sq : 0 < (∫ x, g x^2 ∂μ) := e.symm ▸ pd
    obtain ⟨v,hv,nv⟩ := (active (cg.pow 2) (fun _ => sq_nonneg _)).mp sq
    have pos := (active (μ := μ) cg.abs (fun _ => abs_nonneg _)).mpr
      ⟨v,hv,abs_ne_zero.mpr (fun h => nv (by simp [h]))⟩
    obtain ⟨a,pa,ha⟩ := exists_between (half_pos pos)
    obtain ⟨x,hx,y,hy,l,n,p⟩ := opposite (μ := μ) (k := k) (m := m) st pa
      (show 2*a < ∫ x, |g x| ∂μ by linarith only [ha])
    exact ⟨μ,pr,st,x,hx,y,hy,l,n.trans_lt (neg_neg_of_pos pa),pa.trans_le p⟩
  rintro ⟨μ,pr,st,x,hx,y,hy,_,_,py⟩
  have pos := (active (μ := μ) (cg.pow 2) (fun _ => sq_nonneg _)).mpr
    ⟨y,hy,pow_ne_zero _ py.ne'⟩
  exact ⟨_,pos,μ,pr,st,rfl⟩

#print axioms overlap
end
end GlobalEnvZ.Crossing.Net
