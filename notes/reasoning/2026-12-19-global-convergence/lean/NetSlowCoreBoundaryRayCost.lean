import NetSlowCoreBoundaryRadial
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

def Ray.cost (r : Ray) (P : Pair → ℝ) (s : ℝ) :=
  r.across (r.state s) + r.along (r.state s) + fderiv ℝ P (r.pair s) (r.drift s)

theorem Ray.cost_cont (r : Ray) {P : Pair → ℝ} (cp : ContDiff ℝ 1 P) :
    Continuous (r.cost P) := by
  have cj := (smooth_velocity K₀ 0 E₀ R₀).continuous_fderiv (by norm_num)
  have cr := r.state_cont
  have ca : Continuous (fun s => r.across (r.state s) + r.along (r.state s)) := by
    unfold Ray.across Ray.along sigma
    fun_prop
  exact ca.add (((cp.continuous_fderiv one_ne_zero).comp
    (cr.prodMk continuous_const)).clm_apply r.drift_cont)

theorem Ray.cost_origin (r : Ray) {P : Pair → ℝ} (cp : ContDiff ℝ 1 P)
    (flat : ∀ v, P (p₀,v) = P (p₀,0)) :
    r.cost P 0 = r.across p₀ + r.along p₀ := by
  let v := direction r.v
  let w := (r.drift 0).2
  let y := fun t : ℝ => (p₀,v + t • w)
  have d : HasDerivAt y (r.drift 0) 0 := by
    have e : r.drift 0 = (0,w) := by
      apply Prod.ext
      · change F₀ (r.state 0) = 0
        rw [r.flow,zero_smul]
      rfl
    rw [e]
    have a : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v)
    exact (hasDerivAt_const _ p₀).prodMk a
  have o : y 0 = r.pair 0 := by simp [Ray.pair,Ray.state,y,v]
  have j := (cp.differentiable one_ne_zero (r.pair 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d o.symm
  rw [show P ∘ y = fun _ => P (p₀,0) from funext fun t => flat _] at j
  rw [Ray.cost,j.unique (hasDerivAt_const 0 _),add_zero,show r.state 0 = p₀ by simp [Ray.state]]

theorem Ray.score (r : Ray) (P : Pair → ℝ) (c s : ℝ) :
    defect K₀ 0 E₀ R₀ P (r.pair s) + c * longitudinal K₀ 0 E₀ R₀ (r.state s) =
      s^2 * (r.cost P s + (c-1)*r.along (r.state s)) := by
  unfold defect
  rw [r.factor,map_smul,smul_eq_mul,add_right_comm]
  change planeRate K₀ 0 E₀ R₀ c (r.pair s) + _ = _
  rw [r.plane,Ray.cost]
  ring

end Rim
#print axioms Rim.Ray.cost_origin
#print axioms Rim.Ray.score
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
