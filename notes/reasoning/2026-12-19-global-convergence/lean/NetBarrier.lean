import NetJoint
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem barrier (st : Stationary k m μ) (L : Lin) (B : ℝ)
    (fall : ∀ x ∈ pool E R, B < L x → L (velocity k m E R x) < 0)
    {x : pool E R} (hx : x ∈ μ.support) : L x.val ≤ B := by
  let f : ℝ → ℝ := fun s => min (B-s) 0
  have cf : Continuous f := by unfold f; fun_prop
  let G := fun b => ∫ s in (0:ℝ)..b, f s
  have d (r : ℝ) : HasDerivAt G (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 r)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have cg : ContDiff ℝ 1 G := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨fun t => (d t).differentiableAt, (show deriv G = f from funext fun t =>
      (d t).deriv).symm ▸ cf⟩
  have c : ContDiff ℝ 1 (G ∘ L) := cg.comp L.contDiff
  have e (y : Species) : rate k m E R (G ∘ L) y = f (L y)*L (velocity k m E R y) := by
    unfold rate
    rw [fderiv_comp y (d (L y)).differentiableAt L.differentiableAt,
      (d (L y)).hasFDerivAt.fderiv,L.hasFDerivAt.fderiv]
    simp [mul_comm]
  have pos (y : pool E R) (h : B < L y.val) : 0 < rate k m E R (G ∘ L) y.val := by
    rw [e]
    exact mul_pos_of_neg_of_neg ((min_le_left _ _).trans_lt (sub_neg.mpr h))
      (fall y.val y.property h)
  have nn (y : pool E R) : 0 ≤ rate k m E R (G ∘ L) y.val := by
    rcases lt_or_ge B (L y.val) with l|l
    · exact (pos y l).le
    rw [e,show f (L y.val) = 0 from min_eq_right (sub_nonneg.mpr l),zero_mul]
  by_contra! h
  have p := (active (μ := μ) ((rate_cont c).comp continuous_subtypeVal) nn).mpr
    ⟨x,hx,(pos x h).ne'⟩
  exact p.ne' (st _ c)

#print axioms barrier
end
end GlobalEnvZ.Crossing.Net
