import NetSlowCoreBoundarySpace
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}
namespace Path
variable (g : Path k m E R z)
include g

theorem stop {i : Fin 8} {b : ℝ} (flat : ∀ t, z t i = b) (t) :
    velocity k m E R (z t) i = 0 := by
  have d := hasDerivAt_pi.mp (g.diff t) i
  apply d.unique
  change HasDerivAt (fun s => z s i) 0 t
  rw [funext flat]
  exact hasDerivAt_const _ _

theorem r_deriv {b : ℝ} (pb : 0 < b) (flat : ∀ t, z t 3 = b)
    (w : W k m E R z 5 ∈ regular (space z)) : W k m E R z 4 ∈ regular (space z) := by
  have e : ((k 5*b : ℝ):ℂ) • W k m E R z 4 =
      (k 4:ℂ) • W k m E R z 2 + (k 6:ℂ) • W k m E R z 5 := by
    funext t
    have f : (fun s => k 4*z s 2+k 6*z s 5-k 5*b*z s 4) = fun _ => m*b := by
      funext s
      have l := g.stop flat s
      simp [velocity,envz_field,flat] at l
      linarith only [l]
    have d := hasDerivAt_pi.mp (g.diff t)
    have q := (((d 2).const_mul (k 4)).add ((d 5).const_mul (k 6))).sub
      ((d 4).const_mul (k 5*b))
    have a := q.unique (show HasDerivAt (fun s => k 4*z s 2+k 6*z s 5-k 5*b*z s 4) 0 t by
      rw [f]; exact hasDerivAt_const _ _)
    simpa [W] using congrArg Complex.ofReal (sub_eq_zero.mp a).symm
  apply remove (mul_pos (g.rates 5) pb).ne'
  rw [e,eq2]
  let H := regular (space z)
  exact H.add_mem (H.smul_mem _ (H.sub_mem (H.smul_mem _ g.free) (H.smul_mem _ g.atp)))
    (H.smul_mem _ w)

end Path
end Modes
#print axioms Modes.Path.r_deriv
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
