import NetSlowCoreBoundaryMomentFailure
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def defect (k : Nine.Rates) (m E R : ℝ) (P : Pair → ℝ) (u : Pair) :=
  speed k m E R u * instant k m E R u + fderiv ℝ P u (cleared k m E R u)

theorem dual (fail : Failure k m E R p z) :
    ∃ S, Edge k m E R p S ∧ ∀ P : Pair → ℝ, ContDiff ℝ 1 P →
      ∃ u ∈ liftSet k m E R S, 0 ≤ defect k m E R P u := by
  obtain ⟨S,H,μ,pr,le,zero⟩ := necessary_moments fail
  refine ⟨S,H,?_⟩
  intro P cp
  let X := liftSet k m E R S
  let : CompactSpace X := isCompact_iff_compactSpace.mp (lift_compact H.minimal.1.1.compact)
  let A : X → ℝ := fun u => speed k m E R u.val * instant k m E R u.val
  let B : X → ℝ := fun u => fderiv ℝ P u.val (cleared k m E R u.val)
  have ca : Continuous A := (continuous_speed.mul continuous_instant).comp continuous_subtypeVal
  have cb : Continuous B :=
    ((cp.continuous_fderiv one_ne_zero).clm_apply continuous_cleared).comp continuous_subtypeVal
  have ia := ca.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have ib := cb.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have : Nonempty X := (ae_of_all μ (fun _ => True.intro)).exists.nonempty
  obtain ⟨u,_,mx⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set X).Nonempty) (ca.add cb).continuousOn
  refine ⟨u.val,u.property,?_⟩
  have j := integral_mono (ia.add ib) (integrable_const ((A+B) u))
    (show A+B ≤ fun _ => (A+B) u from fun v => mx (mem_univ v))
  rw [integral_add' ia ib,integral_const,probReal_univ,one_smul] at j
  have e : ∫ v, B v ∂μ = 0 := zero P cp
  rw [e,add_zero] at j
  exact le.trans j

theorem convergence (par : legal (k,m,E,R)) (sup : m = 0 → Growth.Y k < R)
    (pos : Growth.PositiveSteady k m E R p) (total : envzCons p = ![E,R])
    (P : Pair → ℝ) (cp : ContDiff ℝ 1 P)
    (neg : ∀ u ∈ liftSet k m E R (pool E R), velocity k m E R u.1 ≠ 0 →
      defect k m E R P u < 0)
    (start : admissible m E R (z 0))
    (der : ∀ t, 0 ≤ t → HasDerivAt z (velocity k m E R (z t)) t) :
    Tendsto z atTop (𝓝 p) := by
  by_contra miss
  have fail : Failure k m E R p z := ⟨par,sup,pos,total,start,der,miss⟩
  obtain ⟨S,H,a⟩ := dual fail
  obtain ⟨u,hu,b⟩ := a P cp
  exact b.not_gt (neg u ⟨⟨H.minimal.1.1.nonneg _ hu.1,H.minimal.1.1.totals _ hu.1⟩,hu.2⟩
    (H.nonzero _ hu.1))

end Rim
#print axioms Rim.convergence
#print axioms Rim.dual
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
