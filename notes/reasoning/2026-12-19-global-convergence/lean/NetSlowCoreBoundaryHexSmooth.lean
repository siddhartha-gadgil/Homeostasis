import NetSlowCoreBoundaryHexCorners
import NetSlowCoreBoundaryHexMinors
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
namespace Hex

theorem coord_smooth : ContDiff ℝ 1 coord := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [coord] <;> fun_prop

theorem minors_smooth : ContDiff ℝ 1 minors := by
  have c : ContDiff ℝ 1 (fun u : Pair => coord u.1) := coord_smooth.comp contDiff_fst
  have d : ContDiff ℝ 1 (fun u : Pair => coord u.2) := coord_smooth.comp contDiff_snd
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [minors,wedge] <;> fun_prop

theorem col_smooth (i : Fin 3) : ContDiff ℝ 1 (col i) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [col,donorCol,diffCol] <;> fun_prop

set_option maxHeartbeats 2000000 in
theorem q_smooth (i : Fin 3) : ContDiff ℝ 1 (q i) := by
  have h : ContDiff ℝ 1 (fun x : Column => front x x) := by unfold front; fun_prop
  have d : ContDiff ℝ 1 (fun x : Minor => back x x) := by unfold back; fun_prop
  exact d.add (h.comp (col_smooth i))

theorem q_rate (i : Fin 3) (x y : Minor) :
    fderiv ℝ (q i) x y = 2 * bil i x y := by
  have d : HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
  have e := ((q_smooth i).differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 d (by simp)
  change HasDerivAt (fun t : ℝ => q i (x+t • y)) _ _ at e
  simp_rw [q_line] at e
  apply e.unique
  have l := hasDerivAt_id' (0:ℝ)
  simpa using! ((((l.const_mul 2).mul_const (bil i x y)).const_add (q i x)).add
    ((l.pow 2).mul_const (q i y)))

end Hex
end Rim
#print axioms Rim.Hex.q_rate
#print axioms Rim.Hex.minors_smooth
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
