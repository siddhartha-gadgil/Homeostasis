import NetLowSensorRoot
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace LowSensor
open Coupled Coupled.Wide Profile Cube Partition
variable {a y z t c h e r : ℝ}

def base (z t c h u w : ℝ) : Species :=
  ![1,z,t,10,200*(u-1-h*w)-c,c,200*(1+h*w)-h,h]

theorem identify (hy : 0 < y) (hs : 0 < s)
    (tx : envzCons (state s z t c h a y r) = ![E,R]) :
    s • stretch (base z t c h (R/y) (s/y)) (y/(200*s)) (a/r) =
      state s z t c h a y r := by
  have b := congrFun tx 1
  simp [envzCons,state] at b
  ext j
  fin_cases j <;> simp [stretch,base,state] <;> field_simp <;> first | ring1 | linarith only [b]

theorem close {u w : ℝ} (pe : 0 < e) (le : e ≤ 1/200)
    (hz : |z-2| ≤ e) (ht : |t-5| ≤ e) (hc : |c-3| ≤ e) (hh : |h-1| ≤ e)
    (hu : |u-4| ≤ e) (pw : 0 < w) (hw : w ≤ e) :
    dist (base z t c h u w) sample ≤ 601*e := by
  rw [abs_le] at hz ht hc hh hu
  have mx := mul_le_mul (show h ≤ 2 by linarith) hw pw.le (by norm_num)
  have mn := mul_pos (show 0 < h by linarith) pw
  apply (dist_pi_le_iff (by positivity : 0 ≤ 601*e)).mpr
  intro j
  fin_cases j <;> simp [Real.dist_eq,base,sample] <;> first
    | linarith
    | apply abs_le.mpr; constructor <;> linarith

#print axioms identify
#print axioms close
end LowSensor
end
end GlobalEnvZ.Crossing.Net
