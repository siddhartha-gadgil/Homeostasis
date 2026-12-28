import NetSlowCoreBoundaryLiftPath
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Occupation
open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] (a : ℝ → X)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem weighted (D : C(X,ℝ)) (pd : ∀ x, 0 < D x) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ g ∈ upper a, ∫ x, D x * g x ∂μ ≤ 0 := by
  obtain ⟨L,one,pos,ann⟩ := separate a
  let w : C(X,ℝ) := ⟨fun x => (D x)⁻¹,D.continuous.inv₀ (fun x => (pd x).ne')⟩
  obtain ⟨x,_,mn⟩ := isCompact_univ.exists_isMinOn ⟨a 0,mem_univ _⟩ w.continuous.continuousOn
  have pw : 0 < L w := by
    have b := pos (w - w x • 1) (by
      intro y
      change 0 ≤ w y - w x * 1
      rw [mul_one]
      exact sub_nonneg.mpr (mn (mem_univ y)))
    rw [map_sub,map_smul,one,smul_eq_mul,mul_one] at b
    exact lt_of_lt_of_le (inv_pos.mpr (pd x)) (sub_nonneg.mp b)
  let M : C(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => L (w*g) / L w
      map_add' := by intros; rw [mul_add,map_add,add_div]
      map_smul' := by intros; simp [mul_div_assoc] }
  have mp : ∀ g, 0 ≤ g → 0 ≤ M g := fun g hg =>
    div_nonneg (pos _ (mul_nonneg (fun y => (inv_pos.mpr (pd y)).le) hg)) pw.le
  have mo : M 1 = 1 := by change L (w*1) / L w = 1; rw [mul_one,div_self pw.ne']
  let f : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g => M g.toContinuousMap
      map_add' := fun g h => M.map_add g.toContinuousMap h.toContinuousMap
      map_smul' := fun c g => M.map_smul c g.toContinuousMap }
  let Λ := PositiveLinearMap.mk₀ f (fun g h => mp g.toContinuousMap h)
  let μ := RealRMK.rieszMeasure Λ
  have rep (g : C(X,ℝ)) : ∫ x, g x ∂μ = M g :=
    RealRMK.integral_rieszMeasure Λ ⟨g,HasCompactSupport.of_compactSpace g⟩

  refine ⟨μ,⟨?_⟩,?_⟩
  · have e : ∫ _ : X, (1:ℝ) ∂μ = 1 := (rep 1).trans mo
    rw [integral_const,smul_eq_mul,mul_one] at e
    change (μ univ).toReal = 1 at e
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),e,ENNReal.ofReal_one]
  intro g hg
  have j : w * D = 1 := by ext y; exact inv_mul_cancel₀ (pd y).ne'
  change (∫ y, (D*g) y ∂μ) ≤ 0
  rw [rep]
  change L (w*(D*g)) / L w ≤ 0
  rw [← mul_assoc,j,one_mul]
  exact div_nonpos_of_nonpos_of_nonneg (ann g hg) pw.le

end Occupation
#print axioms Occupation.weighted
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
