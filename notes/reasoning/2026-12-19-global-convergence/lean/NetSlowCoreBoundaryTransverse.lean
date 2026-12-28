import NetSlowCoreBoundaryLogPath
import NetSlowCoreBoundaryTransport
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable (q : Model k E R (region m E R))
variable (hm : 0 ≤ m) (h : Edge k m E R p S)

theorem obstruction (fail : Failure k m E R p z) :
    ∃ S, ∃ H : Edge k m E R p S, ∃ μ : Measure (sectionSet k m E R S),
      IsProbabilityMeasure μ ∧ (∀ t, MeasurePreserving (shift q fail.par.2.1 H t) μ μ) ∧
      0 ≤ ∫ u, growth k m E R S u ∂μ := by
  obtain ⟨S,H⟩ := extract fail
  have hm := fail.par.2.1
  obtain ⟨x,hx,v,hv,l⟩ := escape q hm H
  have hu : valid k m E R S (x,v) := by
    refine ⟨hx,hv.2,fun c e => ?_⟩
    have a := l 0 le_rfl c
    change v = c • velocity k m E R x at e
    simp [Model.move,e] at a
    exact one_pos.not_ge a
  let : CompactSpace (sectionSet k m E R S) :=
    isCompact_iff_compactSpace.mp (Transverse.compact H.minimal.1.1.compact)
  have b (t : ℝ) (ht : 0 ≤ t) : 0 ≤ height q (x,v) t :=
    by
      unfold height
      apply div_nonneg _ (by norm_num)
      apply Real.log_nonneg
      apply size_lower
      unfold strip
      exact l t ht _
  obtain ⟨μ,pr,st,le⟩ := Occupation.signed (path q hm H hu) (growth k m E R S)
    (height q (x,v)) 0 (fun t ht => ⟨height_rate q hm H hu t,b t ht⟩)
  exact ⟨S,H,μ,pr,fun t => Occupation.preserve _ (path_cont q hm H hu) st t
    (shift q hm H t) (fun s _ => shift_path q hm H hu s t),le⟩

theorem invariant_growth (fail : Failure k m E R p z) :
    ∃ S, ∃ H : Edge k m E R p S, ∃ μ : Measure (sectionSet k m E R S),
      IsProbabilityMeasure μ ∧ (0 ≤ ∫ u, growth k m E R S u ∂μ) ∧
        ∃ q : Model k E R (region m E R), ∀ t,
          MeasurePreserving (shift q fail.par.2.1 H t) μ μ := by
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  obtain ⟨T,H,μ,pr,inv,le⟩ := obstruction q fail
  exact ⟨T,H,μ,pr,le,q,inv⟩

end Rim
#print axioms Rim.invariant_growth
#print axioms Rim.obstruction
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
