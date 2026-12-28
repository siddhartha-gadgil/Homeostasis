import NetSlowCoreBoundaryGapCriterion
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem equality_level (H : Edge k m E R p S) {μ : Measure (liftSet k m E R S)}
    (law : MomentLaw k m E R S μ) {δ : ℝ} (pd : 0 < δ) (gap : Gap k m E R S μ δ)
    (P : Pair → ℝ) (cp : ContDiff ℝ 1 P)
    (neg : ∀ u ∈ liftSet k m E R S, defect k m E R P u ≤ 0) (i : Fin 8) (a : ℝ) :
    ∃ u ∈ liftSet k m E R S, defect k m E R P u = 0 ∧ u.1 i ≠ a := by
  obtain ⟨pr,le,zero⟩ := law
  let X := liftSet k m E R S
  let : CompactSpace X := isCompact_iff_compactSpace.mp (lift_compact H.minimal.1.1.compact)
  let A : X → ℝ := fun u => speed k m E R u.val * instant k m E R u.val
  let B : X → ℝ := fun u => fderiv ℝ P u.val (cleared k m E R u.val)
  have ca : Continuous A := (continuous_speed.mul continuous_instant).comp continuous_subtypeVal
  have cb : Continuous B :=
    ((cp.continuous_fderiv one_ne_zero).clm_apply continuous_cleared).comp continuous_subtypeVal
  have ia := ca.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ib := cb.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have nn : ∀ u, 0 ≤ -(A u + B u) := fun u => neg_nonneg.mpr (neg _ u.property)
  have j := integral_nonneg (μ := μ) nn
  have e : ∫ v, B v ∂μ = 0 := zero P cp
  have eq : (∫ u, -(A u + B u) ∂μ) = 0 := by
    apply le_antisymm _ j
    rw [integral_neg,integral_add ia ib,e,add_zero]
    exact neg_nonpos.mpr le
  have ae := (integral_eq_zero_iff_of_nonneg nn (ia.add ib).neg).mp eq
  by_contra! no
  let w : X → ℝ := fun u => speed k m E R u.val
  have cw : Continuous w := continuous_speed.comp continuous_subtypeVal
  have iw := cw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have pw (u : X) : 0 < w u := size_pos (H.nonzero _ u.property.1)
  have pos : 0 < ∫ u, w u ∂μ := by
    apply lt_of_le_of_ne (integral_nonneg fun u => (pw u).le)
    intro b
    obtain ⟨u,hu⟩ := ((integral_eq_zero_iff_of_nonneg (fun u => (pw u).le) iw).mp b.symm).exists
    exact (pw u).ne' hu
  have z : (∫ u, w u * deviation i a u.val.1 ∂μ) = 0 := by
    rw [← integral_zero X ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [ae] with u hu
    have j := no _ u.property (neg_eq_zero.mp hu)
    simp [deviation,j]
  exact (mul_pos pd pos).not_ge ((gap i a).trans_eq z)

theorem level_convergence (par : legal (k,m,E,R)) (sup : m = 0 → Growth.Y k < R)
    (pos : Growth.PositiveSteady k m E R p) (total : envzCons p = ![E,R])
    (P : Pair → ℝ) (cp : ContDiff ℝ 1 P) (i : Fin 8) (a : ℝ)
    (neg : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      defect k m E R P u ≤ 0 ∧ (defect k m E R P u = 0 → u.1 i = a))
    (start : admissible m E R (z 0))
    (der : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) :
    Tendsto z atTop (𝓝 p) := by
  by_contra miss
  have fail : Failure k m E R p z := ⟨par,sup,pos,total,start,der,miss⟩
  obtain ⟨S,H,μ,law⟩ := necessary_moments fail
  obtain ⟨δ,pd,g⟩ := uniform_gap (D := {(k,m,E,R)}) isCompact_singleton (by simpa using par)
  have test (u : Pair) (hu : u ∈ liftSet k m E R S) :=
    neg u ⟨⟨H.minimal.1.1.nonneg _ hu.1,H.minimal.1.1.totals _ hu.1⟩,hu.2⟩ (H.nonzero _ hu.1)
  obtain ⟨u,hu,e,n⟩ := equality_level H law pd (g (mem_singleton _) fail H law)
    P cp (fun u hu => (test u hu).1) i a
  exact n ((test u hu).2 e)

end Rim
#print axioms Rim.level_convergence
#print axioms Rim.equality_level
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
