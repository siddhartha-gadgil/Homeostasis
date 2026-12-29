import NetSlowCoreBoundaryWindowLowInputMidpointSensor
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

open AllCapture
variable {ε U c T P : ℝ}


theorem core_delivery (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hu : u ∈ S) :
    k 7*u 5 ≤ SlowCore.speed k E R*E := by
  obtain ⟨w,hw,mw⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_apply 5).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift w hw
  have loc : IsLocalMax (fun t => x t 5) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mw (mem t)
  have e := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dx 0) 5)
  rw [hx] at e
  have fl := flux_stationary hk hm he (show w ∈ pool E R from ⟨hs.nonneg _ hw,hs.totals _ hw⟩) e
  exact (mul_le_mul_of_nonneg_left (show u 5 ≤ w 5 from mw hu) (hk 7).le).trans fl

theorem midpoint_supply (w : Residence k P T) (hp : Growth.PositiveSteady k m E R v)
    (he : 0 < E) (hm : 0 ≤ m) (tv : envzCons v = ![E,R]) :
    v 0 ≤ P*((SlowCore.speed k E R+m)*E) ∧
    mobile v ≤ (T+1/k 10)*((SlowCore.speed k E R+m)*E) := by
  let j := k 7*v 5+m*E
  have a := hp.2 0
  have h := hp.2 7
  have y := hp.2 6
  have z := hp.2 2
  have r := hp.2 1
  simp [envz_field] at a h y z r
  have n := hp.1
  have q (i) := mul_nonneg hm (n i).le
  have f : j = k 4*v 2+m*mobile v := by
    unfold j mobile
    linarith only [a,h,z,r]
  have o : k 10*v 7 ≤ j := by
    unfold j
    linarith only [h,y,q 6,q 7,mul_nonneg hm he.le]
  have l : k 4*v 2+m*v 2 ≤ j := by
    unfold mobile at f
    linarith only [f,q 0,q 1,q 7]
  have e : v 2 ≤ (1/k 4)*j := by
    apply le_of_mul_le_mul_left _ (w.pos 4)
    linarith only [l,q 2,congrArg (fun x => x*j) (mul_one_div_cancel (w.pos 4).ne')]
  have g : v 1 ≤ (1/input k)*j := by
    apply le_of_mul_le_mul_left _ (w.pos 2)
    linarith only [z,l,congrArg (fun x => x*j) w.atp,mul_le_mul_of_nonneg_left e (w.pos 3).le]
  have b : v 0 ≤ P*j := by
    apply le_of_mul_le_mul_left _ (w.pos 0)
    linarith only [a,h,q 0,q 7,congrArg (fun x => x*j) w.adp,mul_le_mul_of_nonneg_left g (w.pos 1).le]
  have d : v 7 ≤ (1/k 10)*j := by
    apply le_of_mul_le_mul_left _ (w.pos 10)
    linarith only [o,congrArg (fun x => x*j) (mul_one_div_cancel (w.pos 10).ne')]
  have fl := flux_stationary w.pos hm he (show v ∈ pool E R from ⟨fun i => (n i).le,tv⟩) (hp.2 5)
  have up : j ≤ (SlowCore.speed k E R+m)*E := by unfold j; linarith only [fl]
  refine ⟨b.trans (mul_le_mul_of_nonneg_left up w.pp.le),?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left up (add_pos w.pt (one_div_pos.mpr (w.pos 10))).le)
  unfold mobile
  linarith only [b,g,e,d,congrArg (fun x => x*j) w.total]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_supply
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
