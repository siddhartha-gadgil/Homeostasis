import NetSlowCoreBoundaryRayLimit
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

theorem matched_obstruction {P : Pair → ℝ} (cp : ContDiff ℝ 1 P)
    (flat : ∀ v, P (p₀,v) = P (p₀,0)) {ε : ℝ} (pe : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ c : ℝ, ∃ u ∈ liftSet K₀ 0 E₀ R₀ (pool E₀ R₀),
      (∀ i, 0 < u.1 i) ∧ dist u.1 p₀ < ε ∧ F₀ u.1 ≠ 0 ∧ speed K₀ 0 E₀ R₀ u = s^2 ∧
      5*s^2 < defect K₀ 0 E₀ R₀ P u + c * longitudinal K₀ 0 E₀ R₀ u.1 := by
  have l := lowRay.control cp flat low_sign.1.ne (lt_trans (by norm_num) low_sign.2) pe
  have h := highRay.control cp flat high_sign.1.ne' high_sign.2 pe
  filter_upwards [l,h,self_mem_nhdsWithin] with s ls hs ps c
  change 0 < s at ps
  obtain ⟨r,pos,near,gain,sign⟩ : ∃ r : Ray, (∀ i, 0 < r.state s i) ∧ dist (r.state s) p₀ < ε ∧
      5 < r.cost P s ∧ 0 ≤ (c-1)*r.along (r.state s) := by
    rcases le_total c 1 with lo|hi
    · refine ⟨lowRay,ls.1,ls.2.1,ls.2.2.1,mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lo) ?_⟩
      have a := ls.2.2.2
      rw [abs_of_neg low_sign.1,abs_lt] at a
      linarith only [a.2]
    refine ⟨highRay,hs.1,hs.2.1,hs.2.2.1,mul_nonneg (sub_nonneg.mpr hi) ?_⟩
    have a := hs.2.2.2
    rw [abs_of_pos high_sign.1,abs_lt] at a
    linarith only [a.1]
  refine ⟨r.pair s,r.mem s pos,pos,near,?_,r.speed_eq s,?_⟩
  · intro e
    have q := r.speed_eq s
    exact (sq_pos_of_pos ps).ne (by simpa [speed,e,size] using q)
  change _ < defect K₀ 0 E₀ R₀ P (r.pair s) + c * longitudinal K₀ 0 E₀ R₀ (r.state s)
  rw [r.score,mul_comm 5]
  exact mul_lt_mul_of_pos_left (gain.trans_le (le_add_of_nonneg_right sign)) (sq_pos_of_pos ps)

end Rim
#print axioms Rim.matched_obstruction
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
