import NetDual
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory Sensor

def Witness (k : Nine.Rates) (m E R δ : ℝ) :=
  ∃ μ : Measure (pool E R), IsProbabilityMeasure μ ∧
    (∀ F : Species → ℝ, ContDiff ℝ 1 F → ∫ x, rate k m E R F x.val ∂μ = 0) ∧
    (∫ x, (speed k m x.val)^2 ∂μ) = δ

theorem dual (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    {δ : ℝ} (pd : 0 ≤ δ) : Bound k m E R δ ↔ Witness k m E R δ := by
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  let g : C(pool E R,ℝ) := ⟨fun x => (speed k m x.val)^2,(show
    Continuous (fun y : Species => (speed k m y)^2) by unfold speed net V; fun_prop).comp
      continuous_subtypeVal⟩
  constructor
  · intro b
    obtain ⟨μ,pr,h⟩ := Variation.probability _ (zero_charge hm hp pd b)
    refine ⟨μ,pr,?_,?_⟩
    · intro F c
      let f : C(pool E R,ℝ) := ⟨_,(rate_cont (k := k) (m := m) (E := E) (R := R) c).comp
        continuous_subtypeVal⟩
      exact h f ⟨F,0,c,fun _ => by rw [zero_mul,add_zero]; rfl⟩
    have e := h (g-ContinuousMap.const _ δ) ⟨fun _ => 0,1,contDiff_const,fun x => by
      simp [rate,g]⟩
    change (∫ x, g x-δ ∂μ) = 0 at e
    rw [integral_sub (g.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const δ),integral_const] at e
    change (∫ y, g y ∂μ) = δ
    simpa using sub_eq_zero.mp e
  rintro ⟨μ,pr,h,e⟩ F c
  have cr : Continuous (fun x : pool E R => rate k m E R F x.val) :=
    (rate_cont c).comp continuous_subtypeVal
  have ne : Nonempty (pool E R) := ⟨⟨p,fun i => (hp.1 i).le,Critical.equilibrium_totals hm p hp.2⟩⟩
  obtain ⟨x,_,mx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (g.continuous.sub cr).continuousOn
  refine ⟨x.val,x.property,?_⟩
  have up := integral_mono (μ := μ)
    ((g.continuous.sub cr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _) (fun y => mx (mem_univ y))
  change (∫ y, g y-rate k m E R F y.val ∂μ) ≤
    ∫ _ : pool E R, g x-rate k m E R F x.val ∂μ at up
  rw [integral_sub (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),h F c,integral_const] at up
  change (∫ y, g y ∂μ) = δ at e
  rw [e] at up
  simp at up
  exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp up)

#print axioms dual
end
end GlobalEnvZ.Crossing.Net
