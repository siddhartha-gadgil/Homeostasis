import NetSlowCoreBoundaryMean
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open MeasureTheory Sensor
variable {D : Set Robust.Params} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
  {φ : ℝ → C(pool E R,pool E R)}

theorem pair_bound (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) (i j : Fin 8) :
    ∃ K > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {μ : Measure (pool E R)}
      [IsProbabilityMeasure μ] {φ : ℝ → C(pool E R,pool E R)}, (k,m,E,R) ∈ D →
        Law k m μ φ → variance μ i ≤ K*variance μ j := by
  obtain ⟨K,hK,line⟩ := rest_line hc hv i j
  obtain ⟨M,bound⟩ := hc.exists_bound_of_continuousOn
    (f := fun q : Robust.Params => q.2.2.1 + q.2.2.2) (by fun_prop)
  obtain ⟨δ,pd,gap⟩ := weighted_gap hc hv
  let B := 2*((1+K)*M)^2
  have pb : 0 ≤ B := by unfold B; positivity
  refine ⟨2*K^2+B/δ,by positivity,?_⟩
  intro k m E R μ inst φ hd h
  obtain ⟨y,a,hy,ha,l⟩ := line hd
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  let b := ∫ x : pool E R, x.val j ∂μ
  let A := moving k m E R
  have ma : MeasurableSet A :=
    (isClosed_eq ((smooth_velocity k m E R).continuous.comp continuous_subtypeVal)
      continuous_const).isOpen_compl.measurableSet
  have diam (x : pool E R) (r) : |x.val r-y r| ≤ M := by
    have u := species_bound _ _ _ hy.2 hy.1
    have v := species_bound _ _ _ x.property.2 x.property.1
    have w : E+R ≤ M := (le_abs_self _).trans (bound _ hd)
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (u.1 r)).trans ((v.2 r).trans w),
      (sub_le_self _ (v.1 r)).trans ((u.2 r).trans w)⟩
  have it (i : Fin 8) (c : ℝ) : Integrable (cost i c) μ :=
    (cost_cont _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ic := (integrable_const (μ := μ) B).indicator ma
  apply (mean_min μ i (y i+a*(b-y j))).trans
  have q : (∫ x, cost i (y i+a*(b-y j)) x ∂μ) ≤
      ∫ x, 2*K^2*cost j b x + A.indicator (fun _ => B) x ∂μ := by
    apply integral_mono (it _ _) (((it j b).const_mul _).add ic)
    intro x
    simp only [Pi.add_apply]
    by_cases e : x ∈ A
    · rw [indicator_of_mem e]
      exact estimate hK.le (diam x i) (diam x j) ha
    rw [indicator_of_notMem e,add_zero]
    have v : velocity k m E R x.val = 0 := not_not.mp e
    have r : x.val i-(y i+a*(b-y j)) = a*(x.val j-b) := by
      linarith only [l x.val x.property v]
    unfold cost
    rw [r,mul_pow]
    have a₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at a₂
    exact mul_le_mul_of_nonneg_right (by linarith only [a₂,sq_nonneg K]) (sq_nonneg _)
  rw [integral_add ((it j b).const_mul _) ic,integral_const_mul,integral_indicator ma,
    setIntegral_const,smul_eq_mul] at q
  apply q.trans
  rw [add_mul]
  apply add_le_add le_rfl
  have g : δ*μ.real A ≤ variance μ j := gap hd h j b
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ pd).mpr
  linarith only [mul_le_mul_of_nonneg_left g pb]

end Eight
#print axioms Eight.pair_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
