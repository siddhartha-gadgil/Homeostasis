import NetSlowCoreJordan
import NetSlowCoreSignFailure
import Mathlib.Analysis.Complex.RealDeriv
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

def imagePt (k : Nine.Rates) (b g d β : ℝ) (y : Species) : ℂ :=
  ↑(corrected k b g d β y) + ↑(y 5)*Complex.I

@[simp] theorem image_re (y : Species) : (imagePt k b g d β y).re = corrected k b g d β y := by
  simp [imagePt]

@[simp] theorem image_im (y : Species) : (imagePt k b g d β y).im = y 5 := by
  simp [imagePt]

theorem v_cont : Continuous (vdot k m E R b g d β) := by
  have h := (Sensor.smooth_velocity k m E R).continuous
  unfold vdot tangent Cut.total lag read
  fun_prop

theorem image_deriv (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => imagePt k b g d β (x s))
      (↑(vdot k m E R b g d β (x t)) + ↑(velocity k m E R (x t) 5)*Complex.I) t :=
  (corrected_deriv (k := k) (b := b) (g := g) (d := d) (β := β) (dx t)).ofReal_comp.add
    ((hasDerivAt_pi.mp (dx t) 5).ofReal_comp.mul_const Complex.I)

theorem image_c1 (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t) :
    ContDiff ℝ 1 (fun s => imagePt k b g d β (x s)) := by
  have cx : Continuous x := continuous_iff_continuousAt.mpr (fun t => (dx t).continuousAt)
  have v : Continuous (fun t => vdot k m E R b g d β (x t)) := v_cont.comp cx
  have w := (Sensor.smooth_velocity k m E R).continuous.comp cx
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (image_deriv dx t).differentiableAt,?_⟩
  have eq := funext (fun t => (image_deriv (b := b) (g := g) (d := d) (β := β) dx t).deriv)
  rw [eq]
  exact (Complex.continuous_ofReal.comp v).add
    ((Complex.continuous_ofReal.comp ((continuous_apply 5).comp w)).mul continuous_const)

#print axioms image_deriv
#print axioms image_c1
end
end GlobalEnvZ.Crossing.Net.SlowCore
