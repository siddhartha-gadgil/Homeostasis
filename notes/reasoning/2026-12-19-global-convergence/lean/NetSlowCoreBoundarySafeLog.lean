import NetSlowCoreBoundaryZeroLevel
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem safe_log {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    (w : X → ℝ) (cw : Continuous w) (pw : ∀ x ∈ K, 0 < w x) :
    ∃ L : ℝ → ℝ, ContDiff ℝ 1 L ∧ ∀ x ∈ K, HasDerivAt L (w x)⁻¹ (w x) := by
  obtain ⟨d,pd,b⟩ : ∃ d > (0:ℝ), ∀ x ∈ K, d ≤ w x := by
    by_cases h : K.Nonempty
    · obtain ⟨x,hx,mn⟩ := hc.exists_isMinOn h cw.continuousOn
      exact ⟨w x,pw x hx,fun _ hy => mn hy⟩
    exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩
  let f := fun t => (max d t)⁻¹
  have c : Continuous f := (continuous_const.max continuous_id).inv₀
    (fun t => (pd.trans_le (le_max_left d t)).ne')
  let L := fun t => ∫ s in (0:ℝ)..t, f s
  have a (t : ℝ) : HasDerivAt L (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  refine ⟨L,contDiff_one_iff_deriv.mpr ⟨fun t => (a t).differentiableAt,?_⟩,?_⟩
  · rw [show deriv L = f from funext fun t => (a t).deriv]
    exact c
  intro x hx
  simpa only [f,max_eq_right (b x hx)] using a (w x)

end Rim
#print axioms Rim.safe_log
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
