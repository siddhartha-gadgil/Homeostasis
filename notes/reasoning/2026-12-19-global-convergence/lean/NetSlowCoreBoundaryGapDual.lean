import NetSlowCoreBoundaryMomentGap
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable {D : Set Robust.Params}

theorem gap_dual (H : Edge k m E R p S) {μ : Measure (liftSet k m E R S)}
    (law : MomentLaw k m E R S μ) {δ : ℝ} (gap : Gap k m E R S μ δ)
    (P : Pair → ℝ) (cp : ContDiff ℝ 1 P) (i : Fin 8) (a c : ℝ) (nc : 0 ≤ c) :
    ∃ u ∈ liftSet k m E R S, c * δ * speed k m E R u ≤
      defect k m E R P u + c * (speed k m E R u * deviation i a u.1) := by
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
  let w : X → ℝ := fun u => speed k m E R u.val
  let f : X → ℝ := fun u => w u * deviation i a u.val.1
  have cw : Continuous w := continuous_speed.comp continuous_subtypeVal
  have cf : Continuous f := cw.mul ((show Continuous (deviation i a) by unfold deviation; fun_prop).comp
    continuous_subtypeVal.fst)
  have iw := cw.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have jf := cf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  let U := fun v : X => A v + B v + c * f v - c * δ * w v
  have cu : Continuous U := ((ca.add cb).add (continuous_const.mul cf)).sub (continuous_const.mul cw)
  have : Nonempty X := (ae_of_all μ (fun _ => True.intro)).exists.nonempty
  obtain ⟨u,_,mx⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set X).Nonempty) cu.continuousOn
  refine ⟨u.val,u.property,sub_nonneg.mp ?_⟩
  have j := integral_mono (((ia.add ib).add (jf.const_mul c)).sub (iw.const_mul (c*δ)))
    (integrable_const (U u)) (show U ≤ fun _ => U u from fun v => mx (mem_univ v))
  rw [integral_sub' ((ia.add ib).add (jf.const_mul c)) (iw.const_mul (c*δ)),
    integral_add' (ia.add ib) (jf.const_mul c),integral_add' ia ib,integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul] at j
  have e : ∫ v, B v ∂μ = 0 := zero P cp
  rw [e,add_zero,mul_assoc c δ] at j
  exact le_trans (sub_nonneg.mpr (le_add_of_nonneg_of_le le
    (mul_le_mul_of_nonneg_left (gap i a) nc))) j

end Rim
#print axioms Rim.gap_dual
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
