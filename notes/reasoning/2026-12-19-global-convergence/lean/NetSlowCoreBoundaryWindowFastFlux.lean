import NetSlowCoreBoundaryWindowFastRates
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

set_option maxHeartbeats 1200000 in
theorem raw_flux (h : Comparisons k q) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) :
    39*q*v 2 ≤ (q+m)*v 0 ∧ 20*v 5 ≤ v 2 ∧ 20*v 7 ≤ v 2 ∧
      k 8*v 0*v 6 ≤ q*v 2+k 9*v 7 ∧ k 10*v 7 ≤ q*v 2 ∧ k 5*v 3*v 4 ≤ q*v 2+k 6*v 5 ∧
      k 1*v 1 = k 0*v 0+m*(v 0+v 7) := by
  have a := hp.2 0
  have t := hp.2 2
  have p := hp.2 3
  have c := hp.2 5
  have y := hp.2 6
  have z := hp.2 7
  simp [envz_field] at a t p c y z
  have n := hp.1
  have d (i) := mul_nonneg hm (n i).le
  have e := mul_le_mul_of_nonneg_right h.phos (n 2).le
  have f : k 1*v 1 = k 0*v 0+m*(v 0+v 7) := by linarith only [a,z]
  have j : k 7*v 5 ≤ q*v 2 := by linarith only [p,c,d 3,d 5,e]
  have o : k 10*v 7 ≤ q*v 2 := by linarith only [j,y,z,d 6,d 7]
  have low : 20*v 7 ≤ v 2 := by
    apply le_of_mul_le_mul_left _ h.scale
    linarith only [o,mul_le_mul_of_nonneg_right h.hydro (n 7).le]
  refine ⟨?_,?_,low,?_,o,?_,f⟩
  · have l : 2*v 2 ≤ v 1 := by
      apply le_of_mul_le_mul_left _ (h.pos 2)
      linarith only [t,mul_le_mul_of_nonneg_right h.select (n 2).le,d 2]
    have mq : m*v 7 ≤ q*v 2 := by linarith only [j,y,z,d 6,mul_pos (h.pos 10) (n 7)]
    rcases le_total (k 0) q with lo|hi
    · linarith only [f,mq,mul_le_mul_of_nonneg_right h.adp (n 1).le,
        mul_le_mul_of_nonneg_left l h.scale.le,mul_le_mul_of_nonneg_right lo (n 0).le]
    have a : 39*k 0*v 2 ≤ (k 0+m)*v 0 := by
      linarith only [f,mq,mul_le_mul_of_nonneg_right h.release (n 1).le,
        mul_le_mul_of_nonneg_left l (h.pos 0).le,mul_le_mul_of_nonneg_right hi (n 2).le]
    apply le_of_mul_le_mul_left _ (h.pos 0)
    linarith only [mul_le_mul_of_nonneg_left a h.scale.le,mul_le_mul_of_nonneg_right hi (d 0)]
  · apply le_of_mul_le_mul_left _ h.scale
    linarith only [j,mul_le_mul_of_nonneg_right h.transfer (n 5).le]
  · linarith only [y,d 6,j]
  linarith only [p,e,d 3]

theorem equilibrium_flux {e r : ℝ} (h : Regime k e r q) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) :
    20*v 2 ≤ v 0+v 7 ∧ 20*v 5 ≤ v 2 ∧ 20*v 7 ≤ v 2 ∧
      k 8*v 0*v 6 ≤ 3*q*v 2 ∧ k 5*v 3*v 4 ≤ q*(v 2+v 5) ∧
      k 1*v 1 = k 0*v 0+m*(v 0+v 7) := by
  obtain ⟨_,b,c,d,_,e,f⟩ := raw_flux h.common hm hp
  have n := hp.1
  have t := hp.2 2
  simp [envz_field] at t
  refine ⟨?_,b,c,?_,?_,f⟩
  · have high : k 2*(k 0+m) ≤ q*(k 3+k 4+m) := by
      linarith only [mul_le_mul_of_nonneg_left h.release (h.pos 2).le,
        mul_le_mul_of_nonneg_right h.atp hm,mul_le_mul_of_nonneg_left h.select h.scale.le,
        mul_pos h.scale (h.pos 2)]
    apply le_of_mul_le_mul_left _ (mul_pos h.scale
      (add_pos_of_pos_of_nonneg (add_pos (h.pos 3) (h.pos 4)) hm))
    linarith only [mul_le_mul_of_nonneg_right high (add_pos (n 0) (n 7)).le,
      mul_le_mul_of_nonneg_right h.adp (mul_pos (add_pos_of_pos_of_nonneg (add_pos (h.pos 3) (h.pos 4)) hm) (n 2)).le,
      congrArg (fun r => k 2*r) f,congrArg (fun r => k 1*r) t,
      mul_pos (mul_pos (h.pos 2) (h.pos 0)) (n 7)]
  swap
  · linarith only [e,mul_le_mul_of_nonneg_right h.off (hp.1 5).le]
  linarith only [d,mul_le_mul_of_nonneg_right h.diss (hp.1 7).le,
    mul_le_mul_of_nonneg_left c h.scale.le]

end Fast

end Window
end Rim
#print axioms Rim.Window.Fast.equilibrium_flux
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
