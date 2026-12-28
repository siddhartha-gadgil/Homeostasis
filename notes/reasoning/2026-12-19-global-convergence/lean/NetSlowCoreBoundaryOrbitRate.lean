import NetSlowCoreBoundaryOrbitWeights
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

theorem quad_rate (C : ℝ) (i : Fin 9) (x y : Minor) :
    fderiv ℝ (sizeQ C i) x y = 2 * family C i x y := by
  have d : HasDerivAt (fun t : ℝ => x+t • y) y 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const y).const_add x)
  have e := ((smoothQ C i).differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 d (by simp)
  change HasDerivAt (fun t : ℝ => sizeQ C i (x+t • y)) _ _ at e
  simp_rw [family_line] at e
  apply e.unique
  have l := hasDerivAt_id' (0:ℝ)
  simpa using! ((((l.const_mul 2).mul_const (family C i x y)).const_add (sizeQ C i x)).add
    ((l.pow 2).mul_const (sizeQ C i y)))


theorem gauge_rate {C : ℝ} (hc : C ∈ Icc 1 4) (u w : Pair) (i : Fin 9) :
    fderiv ℝ (gauge C i) u w = 2*family C i (minors u) (mixed u w) := by
  have e := ((smoothQ C i).differentiable one_ne_zero (minors u)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (minor_deriv u w) (by simp)
  rw [quad_rate] at e
  exact (directional (good hc i) u w).unique e

theorem linear_rate {C : ℝ} (hc : C ∈ Icc 1 4) (b K : ℝ)
    {u : Pair} (hu : freePair u) (i : Fin 9) :
    fderiv ℝ (gauge C i) u (both (Binding.linear (Wide.rates C b K)) u) =
      2*family C i (minors u) (compound C 0 0 (minors u)) := by
  have e := evolution C b K 0 0 hu
  simp only [slow,zero_smul,add_zero] at e
  rw [gauge_rate hc,Hex.mixed,e]

end OrbitMetric
end Rim
#print axioms Rim.OrbitMetric.linear_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
