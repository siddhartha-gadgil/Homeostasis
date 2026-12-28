import NetSlowCoreBoundaryMomentLaw
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem necessary_moments (fail : Failure k m E R p z) :
    ∃ S, Edge k m E R p S ∧ ∃ μ, MomentLaw k m E R S μ := by
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  obtain ⟨S,H⟩ := extract fail
  have hm := fail.par.2.1
  obtain ⟨x,hx,v,hv,l⟩ := escape q hm H
  have hu : valid k m E R S (x,v) := by
    refine ⟨hx,hv.2,fun c e => ?_⟩
    have a := l 0 le_rfl c
    change v = c • velocity k m E R x at e
    simp [Model.move,e] at a
    exact one_pos.not_ge a
  have b (t : ℝ) (ht : 0 ≤ t) : 0 ≤ height q (x,v) t :=
    by
      unfold height
      apply div_nonneg _ (by norm_num)
      apply Real.log_nonneg
      apply size_lower
      unfold strip
      exact l t ht _
  let a : ℝ → liftSet k m E R S := fun t => ⟨track q (x,v) t,track_mem q hm H hu t⟩
  refine ⟨S,H,moment_law H a (track_rate q hm H hu) (height q (x,v)) ?_⟩
  intro t ht
  refine ⟨?_,b t ht⟩
  have j := height_rate q hm H hu t
  rw [eval_growth] at j
  have n := nz (carry q hm H hu t).2
  simp only [raw] at n
  simp only [a,track,instant,spin,sigma_direction _ n]
  exact j

end Rim
#print axioms Rim.necessary_moments
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
