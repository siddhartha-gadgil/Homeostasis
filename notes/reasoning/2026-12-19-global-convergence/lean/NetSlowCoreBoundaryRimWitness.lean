import NetSlowCoreBoundaryRimVariation
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
variable (q : Model k E R (region m E R))

theorem noncontracting (h : Failure k m E R p z) :
    ∃ S, Edge k m E R p S ∧ ∃ y w : ℝ → Species, ‖w 0‖ = 1 ∧
      (∀ t, y t ∈ S ∧ HasDerivAt y (velocity k m E R (y t)) t ∧
        HasDerivAt w (fderiv ℝ (velocity k m E R) (y t) (w t)) t ∧
        envzCons (w t) = 0) ∧
      ∀ t ≥ (0:ℝ), ∀ c : ℝ, 1 ≤ ‖w t - c • velocity k m E R (y t)‖ := by
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  obtain ⟨S,H⟩ := extract h
  have hm := h.par.2.1
  obtain ⟨x,hx,v,hv,l⟩ := escape q hm H
  refine ⟨S,H,fun t => q.move t x,fun t => q.push t x v,?_,fun t => ?_,l⟩
  · simpa [Metric.mem_sphere] using hv.1
  have a := physical q hm H.minimal.1 hx t
  exact ⟨a.1,a.2,push_rate q hm H.minimal.1 hx t v,push_total q hm H.minimal.1 hx hv.2 t⟩

end Rim
#print axioms Rim.noncontracting
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
