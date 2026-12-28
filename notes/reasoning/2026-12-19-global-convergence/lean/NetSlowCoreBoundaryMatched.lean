import NetSlowCoreBoundaryRaySigns
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

local notation "F₀" => velocity trialK 0 trialE trialR
local notation "J₀" => fderiv ℝ F₀
local notation "K₀" => trialK
local notation "E₀" => trialE
local notation "R₀" => trialR
local notation "p₀" => trialP

def Ray.state (r : Ray) (s : ℝ) := p₀ + (s * scale r.f) • r.d
def Ray.pair (r : Ray) (s : ℝ) : Pair := (r.state s,direction r.v)

theorem Ray.flow (r : Ray) (s : ℝ) : F₀ (r.state s) = s • direction r.f := by
  rw [Ray.state,r.exact_field,direction,smul_smul]

theorem Ray.speed_eq (r : Ray) (s : ℝ) : speed K₀ 0 E₀ R₀ (r.pair s) = s^2 := by
  change size (F₀ (r.state s)) = _
  rw [r.flow]
  simp only [size,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  change s^2 * size (direction r.f) = _
  rw [size_direction r.nf,mul_one]

theorem Ray.plane (r : Ray) (s c : ℝ) :
    planeRate K₀ 0 E₀ R₀ c (r.pair s) =
      s^2 * (r.across (r.state s) + c * r.along (r.state s)) := by
  have l : longitudinal K₀ 0 E₀ R₀ (r.state s) = s^2 * r.along (r.state s) := by
    rw [longitudinal,r.flow,Ray.along,sigma,sigma,map_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  unfold planeRate
  rw [r.speed_eq]
  change s^2 * r.across (r.state s) + c * longitudinal K₀ 0 E₀ R₀ (r.state s) = _
  rw [l]
  ring

theorem Ray.mem (r : Ray) (s : ℝ) (pos : ∀ i, 0 < r.state s i) :
    r.pair s ∈ liftSet K₀ 0 E₀ R₀ (pool E₀ R₀) := by
  refine ⟨⟨fun i => (pos i).le,?_⟩,size_direction r.nv,?_,?_⟩
  · simp [Ray.pair,Ray.state,map_add,map_smul,r.mass,trial_parameters.2.2.1]
  · simp [Ray.pair,direction,map_smul,r.tangent]
  change ∑ i, F₀ (r.state s) i * direction r.v i = 0
  rw [Ray.state,r.exact_field]
  simp only [direction,Pi.smul_apply,smul_eq_mul]
  simp_rw [show ∀ a b : ℝ, s * scale r.f * a * (scale r.v * b) =
    (s * scale r.f * scale r.v) * (a * b) by intros; ring]
  rw [← Finset.mul_sum,r.orth,mul_zero]

end Rim
#print axioms Rim.Ray.mem
#print axioms Rim.Ray.plane
#print axioms Rim.Ray.speed_eq
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
