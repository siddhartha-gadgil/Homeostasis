import NetSlowCoreBoundaryClockSign
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

def speed (k : Nine.Rates) (m E R : ℝ) (u : Pair) := size (velocity k m E R u.1)
def instant (k : Nine.Rates) (m E R : ℝ) (u : Pair) :=
  sigma (fderiv ℝ (velocity k m E R) u.1) u.2

def cleared (k : Nine.Rates) (m E R : ℝ) (u : Pair) : Pair :=
  let F := velocity k m E R u.1
  let J := fderiv ℝ (velocity k m E R) u.1
  let D := size F
  (D • F,D • (J u.2 - sigma J u.2 • u.2) - tilt F J u.2 • F)

theorem clear_eq {u : Pair} (hf : velocity k m E R u.1 ≠ 0) :
    cleared k m E R u = speed k m E R u • lifted k m E R u := by
  apply Prod.ext
  · rfl
  change _ = size (velocity k m E R u.1) • angular _ _ _
  rw [angular,smul_sub,smul_smul,mul_div_cancel₀ _ (size_pos hf).ne']
  rfl

theorem continuous_speed : Continuous (speed k m E R) := by
  have cv := (smooth_velocity k m E R).continuous
  unfold speed size
  fun_prop

theorem continuous_instant : Continuous (instant k m E R) := by
  have cj := (smooth_velocity k m E R).continuous_fderiv (by norm_num)
  unfold instant sigma
  fun_prop

theorem continuous_cleared : Continuous (cleared k m E R) := by
  have cv := (smooth_velocity k m E R).continuous
  have cj := (smooth_velocity k m E R).continuous_fderiv (by norm_num)
  have ci : Continuous (instant k m E R) := continuous_instant
  have cs : Continuous (speed k m E R) := continuous_speed
  have ct : Continuous (fun u : Pair => tilt (velocity k m E R u.1)
      (fderiv ℝ (velocity k m E R) u.1) u.2) := by unfold tilt; fun_prop
  exact (cs.smul (cv.comp continuous_fst)).prodMk
    ((cs.smul (((cj.comp continuous_fst).clm_apply continuous_snd).sub
      (ci.smul continuous_snd))).sub (ct.smul (cv.comp continuous_fst)))

end Rim
#print axioms Rim.clear_eq
#print axioms Rim.continuous_cleared
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
