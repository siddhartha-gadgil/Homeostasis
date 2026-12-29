import NetSlowCoreBoundaryRepairUnit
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


def adjust (C : ℝ) (k : Nine.Rates) : Op := bridge (base C) * Ring.inverse (bridge k)

theorem adjust_base (hc : C ∈ Icc 1 4) : adjust C (base C) = 1 :=
  Ring.mul_inverse_cancel _ (bridge_unit hc)

theorem adjust_cont (hc : C ∈ Icc 1 4) : ContinuousAt (adjust C) (base C) := by
  have h : ContinuousAt Ring.inverse (bridge (base C)) := by
    obtain ⟨u,hu⟩ := bridge_unit hc
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  exact continuousAt_const.mul (h.comp bridge_cont.continuousAt)

theorem near_units (hc : C ∈ Icc 1 4) :
    ∀ᶠ k in 𝓝 (base C), IsUnit (bridge k) ∧ IsUnit (adjust C k) := by
  apply Filter.Eventually.and
  · exact bridge_cont.continuousAt.eventually (Units.isOpen.eventually_mem (bridge_unit hc))
  · have h : IsUnit (adjust C (base C)) := by rw [adjust_base hc]; exact isUnit_one
    exact (adjust_cont hc).eventually (Units.isOpen.eventually_mem h)

theorem transport (C : ℝ) (hk : IsUnit (bridge k)) (x : Minor) :
    adjust C k (bridge k x) = bridge (base C) x := by
  change (adjust C k * bridge k) x = _
  rw [adjust,mul_assoc,Ring.inverse_mul_cancel _ hk,mul_one]

theorem invariance (hc : C ∈ Icc 1 4) (hk : IsUnit (bridge k)) (x : Minor) (t : ℝ) :
    slack C (adjust C k) k 1 (x+t • axis) = slack C (adjust C k) k 1 x := by
  have a := transport C hk axis
  rw [bridge_axis,bridge_axis] at a
  have b := transport C hk x
  rw [bridge_eval,bridge_eval,map_add,map_smul,a,add_left_inj] at b
  rw [shift,a,b,annihilate hc,mul_zero,add_zero]

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.invariance
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
