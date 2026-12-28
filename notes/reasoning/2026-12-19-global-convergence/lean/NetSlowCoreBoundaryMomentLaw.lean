import NetSlowCoreBoundaryPolynomial
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def MomentLaw (k : Nine.Rates) (m E R : ℝ) (S : Set Species)
    (μ : Measure (liftSet k m E R S)) : Prop :=
  IsProbabilityMeasure μ ∧ (0 ≤ ∫ u, speed k m E R u.val * instant k m E R u.val ∂μ) ∧
    ∀ P : Pair → ℝ, ContDiff ℝ 1 P →
      ∫ u, fderiv ℝ P u.val (cleared k m E R u.val) ∂μ = 0

theorem moment_law (h : Edge k m E R p S) (a : ℝ → liftSet k m E R S)
    (d : ∀ t, HasDerivAt (fun s => (a s).val) (lifted k m E R (a t).val) t)
    (f : ℝ → ℝ) (df : ∀ t ≥ 0, HasDerivAt f (instant k m E R (a t).val) t ∧ 0 ≤ f t) :
    ∃ μ, MomentLaw k m E R S μ := by
  let : CompactSpace (liftSet k m E R S) :=
    isCompact_iff_compactSpace.mp (lift_compact h.minimal.1.1.compact)
  let D : C(liftSet k m E R S,ℝ) :=
    ⟨fun u => speed k m E R u.val,continuous_speed.comp continuous_subtypeVal⟩
  let g : C(liftSet k m E R S,ℝ) :=
    ⟨fun u => instant k m E R u.val,continuous_instant.comp continuous_subtypeVal⟩
  have n (u : liftSet k m E R S) : 0 < speed k m E R u.val :=
    size_pos (h.nonzero _ u.property.1)
  obtain ⟨μ,pr,le,test⟩ := Occupation.moments a D n g f df
  refine ⟨μ,pr,le,?_⟩
  intro P cp
  let W : C(liftSet k m E R S,ℝ) := ⟨fun u => fderiv ℝ P u.val (cleared k m E R u.val),
    ((cp.continuous_fderiv one_ne_zero).clm_apply continuous_cleared).comp continuous_subtypeVal⟩
  apply test ⟨fun u => P u.val,cp.continuous.comp continuous_subtypeVal⟩ W
  intro t
  have e : W (a t) / D (a t) = fderiv ℝ P (a t).val (lifted k m E R (a t).val) := by
    change fderiv ℝ P (a t).val (cleared k m E R (a t).val) / speed k m E R (a t).val = _
    rw [clear_eq (h.nonzero _ (a t).property.1),map_smul,smul_eq_mul,
      mul_div_cancel_left₀ _ (n _).ne']
  rw [e]
  exact ((cp.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (d t)

end Rim
#print axioms Rim.moment_law
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
