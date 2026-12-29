import NetSlowCoreBoundaryRepairTube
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


set_option maxHeartbeats 1400000
theorem diag_scale (C : ℝ) (x y : Minor) (t : ℝ) :
    innerQ C (t • x) (t • y) = t^2*innerQ C x y := by
  rw [iscale,symmetric,iscale,symmetric C y x]
  ring

theorem tax_scale (i : Fin 9) (v : Fin 9 → ℝ) (t : ℝ) :
    tax i (fun j => t*v j) = t*tax i v := by
  fin_cases i <;> simp [tax] <;> ring

theorem slack_scale (C : ℝ) (P : Op) (k : Nine.Rates) (i : Fin 9) (x : Minor) (t : ℝ) :
    slack C P k i (t • x) = t^2 * slack C P k i x := by
  simp only [slack,energyQ,map_smul,diag_scale,tax_scale]
  ring

theorem uniform_pos (hc : C ∈ Icc 1 4) :
    ∀ᶠ k in 𝓝 (base C), ∀ i x, x ≠ 0 → (i = 1 → x 13 = 0) →
      0 < slack C (adjust C k) k i x := by
  filter_upwards [eventually_all.mpr (tube hc)] with k hk i x nx h
  have a : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr nx
  have d := hk i (‖x‖⁻¹ • x) (by
    constructor
    · simp [norm_smul,a]
    · intro e
      simp [Pi.smul_apply,h e])
  rw [slack_scale] at d
  exact pos_of_mul_pos_right d (sq_nonneg _)

end Repair
end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.Repair.uniform_pos
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
