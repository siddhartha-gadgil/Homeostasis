import NetCoupledShift
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]

namespace Coupled

namespace Wide
open Profile

theorem tube (f : Species → Vec → ℝ)
    (cont : ∀ v, ContinuousAt (fun x : Species × Vec => f x.1 x.2) (sample,v))
    (hom : ∀ p v (b : ℝ), f p (b • v) = b^2*f p v)
    (pos : ∀ v, v ≠ 0 → 0 < f sample v) :
    ∀ᶠ p in 𝓝 sample, ∀ v, 0 ≤ f p v := by
  let S := {x : Species × Vec | 0 < f x.1 x.2}
  have sub : ({sample} : Set Species) ×ˢ Metric.sphere (0:Vec) 1 ⊆ interior S := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    change p = sample at hp
    subst p
    have nv : v ≠ 0 := by
      intro e
      change v ∈ Metric.sphere (0:Vec) 1 at hv
      simp [e] at hv
    exact mem_interior_iff_mem_nhds.mpr ((cont v).eventually (lt_mem_nhds (pos v nv)))
  obtain ⟨u,w,hu,_,su,sw,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0:Vec) 1) isOpen_interior sub
  filter_upwards [hu.mem_nhds (su (mem_singleton sample))] with p hp
  intro v
  by_cases e : v = 0
  · simpa [e] using (hom p v 0).ge
  have hv : ‖v‖⁻¹ • v ∈ Metric.sphere (0:Vec) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (by positivity : 0 ≤ ‖v‖⁻¹),inv_mul_cancel₀ (norm_ne_zero_iff.mpr e)]
  have a : 0 < f p (‖v‖⁻¹ • v) := interior_subset (h (show (p,‖v‖⁻¹ • v) ∈ u ×ˢ w from
    ⟨hp,sw hv⟩))
  rw [hom] at a
  exact (pos_of_mul_pos_right a (sq_nonneg _)).le

def augmented (l m o D I N r y b : ℝ) (p : Species) (v : Vec) :=
  cost p l m o D I N (r*amount p) (y*amount p) v + b*(v 5)^2

set_option maxHeartbeats 2000000 in
theorem hom (l m o D I N r y b : ℝ) (p : Species) (v : Vec) (d : ℝ) :
    augmented l m o D I N r y b p (d • v) = d^2*augmented l m o D I N r y b p v := by
  have e : ∀ (u : Vec), flow p l m o D I N (r*amount p) (y*amount p) (d • u) =
      d • flow p l m o D I N (r*amount p) (y*amount p) u := by
    intro u
    ext i; fin_cases i <;> simp [flow] <;> ring
  unfold augmented cost
  rw [e]
  simp [bill,work]
  ring

#print axioms tube
end Wide
end Coupled
end
end GlobalEnvZ.Crossing.Net
