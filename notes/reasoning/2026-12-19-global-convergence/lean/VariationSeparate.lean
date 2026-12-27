import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
open Set Topology MeasureTheory
namespace GlobalEnvZ.Variation
variable {X : Type} [TopologicalSpace X] [CompactSpace X]


theorem average (V : Submodule ℝ C(X,ℝ)) (zero : ∀ g ∈ V, ∃ x, g x = 0) :
    ∃ L : C(X,ℝ) →L[ℝ] ℝ, L 1 = 1 ∧ (∀ g, 0 ≤ g → 0 ≤ L g) ∧ ∀ g ∈ V, L g = 0 := by
  let P := {f : C(X,ℝ) | MapsTo f univ (Ioi 0)}
  have cp : Convex ℝ P := by
    intro f hf g hg a b ha hb hab x hx
    exact convex_Ioi (0:ℝ) (hf hx) (hg hx) ha hb hab
  have op : IsOpen P := ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi
  have dis : Disjoint P (V : Set C(X,ℝ)) := by
    apply disjoint_left.mpr
    intro f hf hv
    obtain ⟨x,hx⟩ := zero f hv
    exact (show 0 < f x from hf (mem_univ x)).ne' hx
  obtain ⟨f,u,lt,le⟩ := geometric_hahn_banach_open cp op V.convex dis
  have n : u ≤ 0 := by simpa using le 0 V.zero_mem
  have neg : f 1 < 0 := (lt 1 (fun _ _ => show (0:ℝ) < 1 from one_pos)).trans_le n
  refine ⟨(f 1)⁻¹ • f,inv_mul_cancel₀ neg.ne,?_,?_⟩
  · intro g hg
    have b : f g ≤ 0 := by
      by_contra! pos
      let c := -f 1 / f g
      have hc : 0 ≤ c := div_nonneg (neg_nonneg.mpr neg.le) pos.le
      have h : 1 + c • g ∈ P := by
        intro x _
        change 0 < 1 + c * g x
        exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc (hg x))
      have a := (lt _ h).trans_le n
      rw [map_add,map_smul,smul_eq_mul,show c * f g = -f 1 from div_mul_cancel₀ _ pos.ne'] at a
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr neg.le) b
  intro g hg
  have b : f g = 0 := by
    by_contra ne
    have a := le _ (V.smul_mem ((u-1)/f g) hg)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ ne] at a
    linarith
  simp [b]

#print axioms average


variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

theorem probability (V : Submodule ℝ C(X,ℝ)) (zero : ∀ g ∈ V, ∃ x, g x = 0) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ g ∈ V, ∫ x, g x ∂μ = 0 := by
  obtain ⟨L,one,pos,ann⟩ := average V zero
  let f : CompactlySupportedContinuousMap X ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g => L g.toContinuousMap
      map_add' := fun g h => L.map_add g.toContinuousMap h.toContinuousMap
      map_smul' := fun c g => L.map_smul c g.toContinuousMap }
  let Λ := PositiveLinearMap.mk₀ f (fun g h => pos g.toContinuousMap h)
  let μ := RealRMK.rieszMeasure Λ
  have rep (g : C(X,ℝ)) : ∫ x, g x ∂μ = L g :=
    RealRMK.integral_rieszMeasure Λ ⟨g,HasCompactSupport.of_compactSpace g⟩
  refine ⟨μ,⟨?_⟩,fun g hg => (rep g).trans (ann g hg)⟩
  have e : ∫ _ : X, (1:ℝ) ∂μ = 1 := (rep 1).trans one
  rw [integral_const,smul_eq_mul,mul_one] at e
  change (μ univ).toReal = 1 at e
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ),e,ENNReal.ofReal_one]

#print axioms probability

end GlobalEnvZ.Variation
