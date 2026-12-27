import NetRegression
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory
variable {μ : Measure (pool E R)}

theorem squared_error [IsProbabilityMeasure μ] (st : Stationary k m μ)
    {f : ℝ → ℝ} (cf : Continuous f) :
    (∫ x, (net k x.val-f (V x.val))^2 ∂μ) =
    (∫ x, (speed k m x.val)^2 ∂μ) + ∫ x, (m*V x.val-f (V x.val))^2 ∂μ := by
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  let a := fun x : pool E R => speed k m x.val
  let b := fun x : pool E R => m*V x.val-f (V x.val)
  have ca : Continuous a := (show Continuous (speed k m) by unfold speed net V; fun_prop).comp
    continuous_subtypeVal
  have cb : Continuous b := (show Continuous (fun x : Species => m*V x-f (V x)) by
    unfold V; fun_prop).comp continuous_subtypeVal
  have e : (∫ x, 2*b x*a x ∂μ) = 0 :=
    orthogonal st (f := fun v => 2*(m*v-f v)) (by fun_prop)
  have terms (x : pool E R) :
      (net k x.val-f (V x.val))^2 = a x^2+b x^2+2*b x*a x := by
    unfold a b speed; ring
  simp_rw [terms]
  have int {g : pool E R → ℝ} (c : Continuous g) : Integrable g μ :=
    c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (int (by fun_prop)) (int (by fun_prop)),e,add_zero,
    integral_add (int (by fun_prop)) (int (by fun_prop))]

theorem unexplained (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) :
    ¬ Robust.good (k,m,E,R) ↔ ∃ (μ : Measure (pool E R)), IsProbabilityMeasure μ ∧
      Stationary k m μ ∧ ∃ δ > (0:ℝ), ∀ f : ℝ → ℝ, Continuous f →
        δ ≤ ∫ x, (net k x.val-f (V x.val))^2 ∂μ := by
  rw [failure hk hm he hr]
  constructor
  · rintro ⟨δ,pd,μ,h,st,e⟩
    refine ⟨μ,h,st,δ,pd,?_⟩
    intro f cf
    have a : Stationary k m μ := st
    rw [squared_error a cf,e]
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
  rintro ⟨μ,h,st,δ,pd,b⟩
  exact ⟨_,pd.trans_le (b (fun v => m*v) (by fun_prop)),μ,h,st,rfl⟩

#print axioms squared_error
#print axioms unexplained
end
end GlobalEnvZ.Crossing.Net
