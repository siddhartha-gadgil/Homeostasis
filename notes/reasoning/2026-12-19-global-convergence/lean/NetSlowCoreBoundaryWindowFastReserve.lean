import NetSlowCoreBoundaryWindowFastFlux
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace Fast
variable {q : ℝ}

def θ (k : Nine.Rates) (m : ℝ) := k 1/(k 1+m)

theorem fraction (h : Regime k E R q) (hm : 0 ≤ m) :
    0 < θ k m ∧ θ k m ≤ 1 ∧ (k 1+m)*θ k m = k 1 := by
  have p := h.pos 1
  have a := add_pos_of_pos_of_nonneg p hm
  exact ⟨div_pos p a,(div_le_one a).mpr (by linarith),mul_div_cancel₀ _ a.ne'⟩

set_option maxHeartbeats 1500000 in
theorem supply (h : Regime k E R q) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (tv : envzCons v = ![E,R]) :
    19*E/20 ≤ v 4 ∧ 4*θ k m*E/5 ≤ v 0 := by
  obtain ⟨t,c,z,y,p,a⟩ := equilibrium_flux h hm hp
  have n := hp.1
  have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tv 0
  have r : v 4+v 5+v 6+v 7 = R := congrFun tv 1
  have sm : 20*v 2 ≤ E := by linarith only [e,t,n 1,n 2,n 3,n 5]
  have out : v 6 ≤ E/100 := by
    apply le_of_mul_le_mul_left _ (h.pos 8)
    have b : k 8*v 6 ≤ q/5 := by
      apply le_of_mul_le_mul_left _ (n 0)
      linarith only [y,mul_le_mul_of_nonneg_left
        (show 15*v 2 ≤ v 0 by linarith only [t,z,n 2]) h.scale.le]
    linarith only [b,h.removal]
  have rr : 19*E/20 ≤ v 4 := by linarith only [out,sm,r,c,z,h.reserve,h.sensor]
  have b : 19*q ≤ k 5*v 4 := by
    linarith only [h.binding,mul_le_mul_of_nonneg_left rr (h.pos 5).le]
  have ps : v 3 ≤ E/100 := by
    apply le_of_mul_le_mul_left _ h.scale
    linarith only [p,mul_le_mul_of_nonneg_right b (n 3).le,
      mul_le_mul_of_nonneg_left sm h.scale.le,mul_le_mul_of_nonneg_left c h.scale.le,
      mul_pos h.scale h.sensor]
  refine ⟨rr,?_⟩
  have mid : 10*(v 0+v 7) ≤ 11*v 0 := by linarith only [z,t,n 0]
  have base : k 1*E ≤ 5/4*((k 1+m)*v 0) := by
    have cap : 9*E/10 ≤ v 0+v 1 := by linarith only [e,sm,c,z,ps,h.sensor]
    linarith only [a,mul_le_mul_of_nonneg_left mid hm,
      mul_le_mul_of_nonneg_left cap (h.pos 1).le,
      mul_le_mul_of_nonneg_right h.release (n 0).le,
      mul_le_mul_of_nonneg_right h.adp (n 0).le,
      mul_pos (h.pos 1) (n 0),mul_nonneg hm (n 0).le]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (h.pos 1) hm)
  linarith only [base,congrArg (fun r => r*E) (fraction h hm).2.2]

end Fast

end Window
end Rim
#print axioms Rim.Window.Fast.supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
