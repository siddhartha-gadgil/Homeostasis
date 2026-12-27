import NetError
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory

theorem opposite {μ : Measure (pool E R)} [IsProbabilityMeasure μ] (st : Stationary k m μ)
    {a : ℝ} (pa : 0 < a) (energy : 2*a < ∫ x, |speed k m x.val| ∂μ) :
    ∃ x ∈ μ.support, ∃ y ∈ μ.support, V x.val = V y.val ∧
      speed k m x.val ≤ -a ∧ a ≤ speed k m y.val := by
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  let f := fun x : pool E R => V x.val
  let g := fun x : pool E R => speed k m x.val
  have cf : Continuous f := vtest.1.comp continuous_subtypeVal
  have cg : Continuous g := (show Continuous (speed k m) by unfold speed net V; fun_prop).comp
    continuous_subtypeVal
  let N := μ.support ∩ {x | g x ≤ -a}
  let P := μ.support ∩ {x | a ≤ g x}
  have cn : IsCompact N := (Measure.isClosed_support.inter (isClosed_le cg continuous_const)).isCompact
  have cp : IsCompact P := (Measure.isClosed_support.inter (isClosed_le continuous_const cg)).isCompact
  by_contra bad
  have dis : Disjoint (f '' N) (f '' P) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact bad ⟨x,hx.1,y,hy.1,e.symm,hx.2,hy.2⟩
  obtain ⟨w,wn,wp,range⟩ := exists_continuous_zero_one_of_isClosed
    (cn.image cf).isClosed (cp.image cf).isClosed dis
  let b := fun u => 2*w u-1
  have cb : Continuous b := by unfold b; fun_prop
  have l : (fun x => |g x|) ≤ᵐ[μ] (fun x => b (f x)*g x+2*a) := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    change |g x| ≤ (2*w (f x)-1)*g x+2*a
    by_cases n : g x ≤ -a
    · have h : w (f x) = 0 := wn (mem_image_of_mem f (show x ∈ N from ⟨hx,n⟩))
      rw [h,abs_of_nonpos (by linarith)]
      linarith
    by_cases p : a ≤ g x
    · have h : w (f x) = 1 := wp (mem_image_of_mem f (show x ∈ P from ⟨hx,p⟩))
      rw [h,abs_of_pos (pa.trans_le p)]
      linarith
    obtain ⟨lo,hi⟩ := range (f x)
    rcases le_total 0 (g x) with z|z
    · rw [abs_of_nonneg z]; linarith only [p,mul_nonneg lo z]
    rw [abs_of_nonpos z]
    linarith only [n,mul_le_mul_of_nonpos_right hi z]
  have int {u : pool E R → ℝ} (c : Continuous u) : Integrable u μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have fi : Integrable (fun x => b (f x)*g x) μ := int ((cb.comp cf).mul cg)
  have up := integral_mono_ae (int cg.abs) (fi.add (integrable_const (2*a))) l
  have e : (∫ x, b (f x)*g x ∂μ) = 0 := orthogonal st cb
  simp only [Pi.add_apply] at up
  rw [integral_add fi (integrable_const _),e,integral_const] at up
  exact energy.not_ge (by simpa [g] using up)

#print axioms opposite
end
end GlobalEnvZ.Crossing.Net
