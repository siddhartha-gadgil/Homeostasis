import NetSlowCoreBoundaryWindowLowInputMidpointSupply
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


structure MidWindow (k : Nine.Rates) (m E R P T : ℝ) : Prop extends Residence k P T where
  he : 0 < E
  hr : 0 < R
  hm : 0 ≤ m
  slow : 1000*magnify k*(T+1/k 10)*SlowCore.speed k E R ≤ 1
  supply : magnify k*(T+1/k 10)*(SlowCore.speed k E R+m) ≤ 1
  small : 16*magnify k*k 8*P*((2*SlowCore.speed k E R+m)*E) ≤ k 9+k 10

set_option maxHeartbeats 1600000 in
theorem midpoint_window (w : MidWindow k m E R P T) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S) (ln : 0 ≤ L)
    (le : L ≤ SlowCore.speed k E R*E)
    (fl : ∀ z ∈ S, |k 7*(z-v) 5| ≤ L) : Midpoint k m E R P T L S v := by
  have hk := w.pos
  have n := hp.1
  have tp := hs.totals _ hv
  obtain ⟨a,g⟩ := midpoint_supply w.toResidence hp w.he w.hm tp
  have gp := one_pos.trans_le (magnify_one hk)
  refine ⟨w.toResidence,hs,hp,hv,w.hm,ln,fl,?_,?_⟩
  · have l : magnify k*mobile v ≤ E := by
      linarith only [mul_le_mul_of_nonneg_left g gp.le,mul_le_mul_of_nonneg_right w.supply w.he.le]
    have t : Critical.W k v ≤ E+R := by
      have tr : v 4+v 5+v 6+v 7 = R := congrFun tp 1
      have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
      have ra := (Critical.coeff hk).1
      have be := (Critical.coeff hk).2.2.1
      unfold magnify Cut.factor mobile at l
      unfold Critical.W
      linarith only [tr,l,n 0,n 1,n 2,n 6,n 7,mul_le_mul_of_nonneg_right tau (n 2).le,
        mul_pos ra (n 1),mul_pos ra (n 2),mul_pos be (n 0),mul_pos be (n 1),mul_pos be (n 2)]
    have drift := Critical.drift (m := m) (E := E) (R := R) hk v
    rw [show velocity k m E R v = 0 from funext hp.2,
      show Critical.W k 0 = 0 by simp [Critical.W]] at drift
    apply le_of_mul_le_mul_left _ (mul_pos (Critical.coeff hk).2.2.2 (n 0))
    linarith only [drift,mul_nonneg w.hm (sub_nonneg.mpr t)]
  have b : v 0+P*L ≤ P*((2*SlowCore.speed k E R+m)*E) := by
    linarith only [a,mul_le_mul_of_nonneg_left le w.pp.le]
  linarith only [w.small,mul_le_mul_of_nonneg_left b (mul_pos gp (hk 8)).le]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_window
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
