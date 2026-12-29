import NetSlowCoreBoundaryRepairShift
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
open Hex
namespace OrbitMetric
namespace Repair
variable {C b K : ℝ}


theorem bridge_eval (k : Nine.Rates) (x : Minor) :
    bridge k x = coreOp k x + x 13 • axis := rfl

theorem trivial (hc : C ∈ Icc 1 4) {x : Minor} (h : bridge (base C) x = 0) : x = 0 := by
  have a := congrArg (innerQ C axis) h
  rw [bridge_eval,mix,annihilate hc,zero_add,iz] at a
  have ne : axis ≠ 0 := fun e => one_ne_zero (α := ℝ) (congrFun e 13)
  have p := (mul_eq_zero.mp a).resolve_right (ipos hc ne).ne'
  rw [bridge_eval,p,zero_smul,add_zero,core_eval] at h
  have t := congrArg (tr 1) h
  simp only [map_sub,map_smul,idemp,sub_self,smul_zero,zero_sub,map_zero,neg_eq_zero,
    smul_eq_zero] at t
  have u := t.resolve_left (by norm_num)
  rw [u,smul_zero,sub_zero,smul_eq_zero] at h
  have v := sub_eq_zero.mp (h.resolve_left (by norm_num))
  have d := gap_bound hc x
  simp only [gap,p,zero_smul,sub_zero,slack,tax1,energyQ,tr0,one_eval,u,iz,← v,
    sub_self,mul_zero] at d
  by_contra nx
  exact (mass_pos nx).not_ge d

theorem bridge_unit (hc : C ∈ Icc 1 4) : IsUnit (bridge (base C)) := by
  let f := bridge (base C)
  have a : f.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr fun _ h => trivial hc h
  have b := LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
    (LinearMap.ker_eq_bot.mp a))
  let e := ContinuousLinearEquiv.ofBijective f a b
  refine ⟨⟨f,e.symm.toContinuousLinearMap,?_,?_⟩,rfl⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact e.apply_symm_apply x
  · apply ContinuousLinearMap.ext
    intro x
    exact e.symm_apply_apply x

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.bridge_unit
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
