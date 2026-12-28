import NetSlowCoreBoundarySpread
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open MeasureTheory Sensor
variable {D : Set Robust.Params} {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
  {φ : ℝ → C(pool E R,pool E R)}

def moving (k : Nine.Rates) (m E R : ℝ) := {x : pool E R | velocity k m E R x.val ≠ 0}

theorem weighted_gap (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) :
    ∃ δ > (0:ℝ), ∀ {k : Nine.Rates} {m E R : ℝ} {μ : Measure (pool E R)}
      [IsProbabilityMeasure μ] {φ : ℝ → C(pool E R,pool E R)}, (k,m,E,R) ∈ D →
        Law k m μ φ → ∀ i a, δ*μ.real (moving k m E R) ≤ ∫ x, cost i a x ∂μ := by
  obtain ⟨T,nt,e,pe,test⟩ := spread hc hv
  refine ⟨e/(1+T.card),by positivity,?_⟩
  intro k m E R μ inst φ hd g i a
  let := isCompact_iff_compactSpace.mp (pool_compact E R)
  let A := moving k m E R
  have ma : MeasurableSet A :=
    (isClosed_eq ((smooth_velocity k m E R).continuous.comp continuous_subtypeVal)
      continuous_const).isOpen_compl.measurableSet
  let f : pool E R → ℝ := cost i a
  have c : Continuous f :=
    (((continuous_apply i).comp continuous_subtypeVal).sub continuous_const).pow 2
  have it (t) (_ : t ∈ T) : Integrable (fun x => f (φ t x)) μ :=
    (c.comp (φ t).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have inv (t) (ht : t ∈ T) : (∫ x, f (φ t x) ∂μ) = ∫ x, f x ∂μ := by
    have l := g.invariant t (nt t ht)
    exact (integral_map l.measurable.aemeasurable c.aestronglyMeasurable).symm.trans
      (by rw [l.map_eq])
  have j : (∫ x, A.indicator (fun _ => e) x ∂μ) ≤
      ∫ x, f x + ∑ t ∈ T, f (φ t x) ∂μ := by
    apply integral_mono_ae ((integrable_const e).indicator ma)
      ((c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
        (integrable_finsetSum _ it))
    filter_upwards [test hd g] with x hx
    by_cases h : x ∈ A
    · rw [indicator_of_mem h]
      exact hx h i a
    rw [indicator_of_notMem h]
    exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [integral_indicator ma,setIntegral_const,smul_eq_mul,
    integral_add (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_finsetSum _ it),integral_finsetSum _ it,
    Finset.sum_congr rfl inv,Finset.sum_const,nsmul_eq_mul] at j
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (1:ℝ)+T.card)).mpr
  change e*μ.real A ≤ (∫ x, f x ∂μ)*(1+T.card)
  linarith only [j]

end Eight
#print axioms Eight.weighted_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
