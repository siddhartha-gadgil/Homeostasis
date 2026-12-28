import NetSlowCoreBoundaryAreaSafe
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory

theorem speed_smooth : ContDiff ℝ 1 (speed k m E R) := by
  have c : ContDiff ℝ 1 (velocity k m E R) := (smooth_velocity k m E R).of_le (by norm_num)
  unfold speed size
  fun_prop

def longitudinal (k : Nine.Rates) (m E R : ℝ) (x : Species) :=
  sigma (fderiv ℝ (velocity k m E R) x) (velocity k m E R x)

theorem speed_slope (u : Pair) :
    fderiv ℝ (speed k m E R) u (cleared k m E R u) =
      2 * (speed k m E R u * longitudinal k m E R u.1) := by
  let y := fun t : ℝ => u + t • cleared k m E R u
  have e : y 0 = u := by simp [y]
  have dy : HasDerivAt y (cleared k m E R u) 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0:ℝ)).smul_const (cleared k m E R u)).const_add u)
  have a := (speed_smooth (k := k) (m := m) (E := E) (R := R)).differentiable one_ne_zero u
  have j := a.hasFDerivAt.comp_hasDerivAt_of_eq 0 dy e.symm
  have b := ((smooth_velocity k m E R).differentiable (by norm_num) u.1).hasFDerivAt
  have l := b.comp_hasDerivAt_of_eq 0 dy.fst (congrArg Prod.fst e).symm
  have z := j.unique (size_rate l)
  rw [z]
  simp only [e,cleared,map_smul,Pi.smul_apply,smul_eq_mul]
  rw [speed,longitudinal,sigma]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Rim
#print axioms Rim.speed_slope
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
