import NetSlowCoreBoundaryAverages
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Occupation
open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] (a : ℝ → X)

variable [MeasurableSpace X] [BorelSpace X]

theorem shift (ca : Continuous a) {μ : Measure X} [IsProbabilityMeasure μ]
    (h : stationary a μ) (r : ℝ) (g w : C(X,ℝ))
    (e : ∀ t ≥ 0, w (a t) = g (a (t+r))) :
    ∫ x, w x ∂μ = ∫ x, g x ∂μ := by
  let f := fun t => g (a t)
  have cf : Continuous f := g.continuous.comp ca
  let G := fun t => ∫ s in (0:ℝ)..t, f s
  have d (t : ℝ) : HasDerivAt G (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  apply sub_eq_zero.mp
  rw [← integral_sub (w.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply h (w-g)
  refine ⟨fun t => G (t+r) - G t,‖g‖ * |r|,fun t ht => ⟨?_,?_⟩⟩
  · change HasDerivAt _ (w (a t) - g (a t)) t
    rw [e t ht]
    simpa only [mul_one] using!
      (((d (t+r)).comp t ((hasDerivAt_id' t).add_const r)).sub (d t))
  have j : G (t+r) - G t = ∫ s in t..t+r, f s := by
    exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals
      (cf.intervalIntegrable 0 t) (cf.intervalIntegrable t (t+r))).symm
  dsimp only
  rw [j,← Real.norm_eq_abs]
  simpa only [add_sub_cancel_left,mul_comm] using
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := t+r) (C := ‖g‖) (f := f) fun s _ => g.norm_coe_le_norm (a s))

end Occupation
#print axioms Occupation.shift
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
