import NetSlowCoreBoundaryRayFailure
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

theorem scalar_limit (P : Species → ℝ) (cp : ContDiff ℝ 1 P) (c : ℝ → ℝ)
    {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ u ∈ liftSet K₀ 0 E₀ R₀ (pool E₀ R₀),
      (∀ i, 0 < u.1 i) ∧ dist u.1 p₀ < ε ∧ F₀ u.1 ≠ 0 ∧ speed K₀ 0 E₀ R₀ u = s^2 ∧
      5 * speed K₀ 0 E₀ R₀ u <
        planeRate K₀ 0 E₀ R₀ (c (speed K₀ 0 E₀ R₀ u)) u +
          speed K₀ 0 E₀ R₀ u * fderiv ℝ P u.1 (F₀ u.1) := by
  have a := matched_obstruction (P := P ∘ Prod.fst) (cp.comp contDiff_fst) (fun _ => rfl) pe
  filter_upwards [a] with s hs
  obtain ⟨u,hu,pos,near,n,e,b⟩ := hs (c (s^2))
  refine ⟨u,hu,pos,near,n,e,?_⟩
  have d := (cp.differentiable one_ne_zero u.1).hasFDerivAt.comp u
    (hasFDerivAt_fst (𝕜 := ℝ) (p := u))
  have j : fderiv ℝ (P ∘ Prod.fst) u (cleared K₀ 0 E₀ R₀ u) =
      speed K₀ 0 E₀ R₀ u * fderiv ℝ P u.1 (F₀ u.1) := by
    rw [d.fderiv,clear_eq n,map_smul,smul_eq_mul]
    rfl
  rw [defect,j,add_right_comm,← e] at b
  exact b

end Rim
#print axioms Rim.scalar_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
