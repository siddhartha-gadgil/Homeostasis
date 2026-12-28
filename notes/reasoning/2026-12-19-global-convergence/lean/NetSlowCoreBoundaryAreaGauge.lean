import NetSlowCoreBoundarySafeLog
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
variable {W : Pair → ℝ}

theorem gauge_rate (a : AreaTest k m E R W) (b : quadratic W) (d : ContDiff ℝ 1 W)
    (u : Pair) (r c : ℝ) :
    fderiv ℝ W u (0,r • u.2 - c • velocity k m E R u.1) = 2*r*W u := by
  let F := velocity k m E R u.1
  let g := fun t : ℝ => (1+t*r)
  let y := fun t : ℝ => (u.1,g t • u.2 - (t*c) • F)
  have v : HasDerivAt g r 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const r).const_add 1)
  have j : HasDerivAt (fun t => t*c) c 0 := by
    simpa only [one_mul] using! ((hasDerivAt_id' (0:ℝ)).mul_const c)
  have e : HasDerivAt y (0,r • u.2 - c • F) 0 :=
    (hasDerivAt_const _ u.1).prodMk ((v.smul_const u.2).sub (j.smul_const F))
  have o : y 0 = u := by simp [y,g]
  have h : HasDerivAt (W ∘ y) (fderiv ℝ W u (0,r • u.2 - c • F)) 0 :=
    (d.differentiable one_ne_zero u).hasFDerivAt.comp_hasDerivAt_of_eq 0 e o.symm
  have z : W ∘ y = fun t => g t ^ 2 * W u := by
    funext t
    exact (a.2.2 _ _ _).trans (b u.1 u.2 _)
  rw [z] at h
  exact h.unique (by simpa [g] using! ((v.pow 2).mul_const (W u)))

end Rim
#print axioms Rim.gauge_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
