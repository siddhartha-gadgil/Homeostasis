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
  small : 16*magnify k*k 8*P*((2*SlowCore.speed k E R+m)*E) ≤ k 9+k 10 ∨
    16*magnify k*k 8*(P+max (4*(P+1/k 10)) (16*(1/k 10)))*SlowCore.capacity k E R ≤ k 9+k 10

theorem residence_cap (w : Residence k P T) (he : 0 < E) (hm : 0 ≤ m)
    (supply : magnify k*(T+1/k 10)*(SlowCore.speed k E R+m) ≤ 1)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) :
    v 6 ≤ Growth.Y k := by
  have hk := w.pos
  have n := hp.1
  have g := (midpoint_supply w hp he hm tp).2
  have gp := one_pos.trans_le (magnify_one hk)
  have l : magnify k*mobile v ≤ E := by
    linarith only [mul_le_mul_of_nonneg_left g gp.le,mul_le_mul_of_nonneg_right supply he.le]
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
  linarith only [drift,mul_nonneg hm (sub_nonneg.mpr t)]

set_option maxHeartbeats 1600000 in
theorem midpoint_window (w : MidWindow k m E R P T) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S) (ln : 0 ≤ L)
    (le : L ≤ SlowCore.speed k E R*E) (cl : L ≤ SlowCore.capacity k E R)
    (fl : ∀ z ∈ S, |k 7*(z-v) 5| ≤ L) : Midpoint k m E R P T L S v := by
  have hk := w.pos
  have n := hp.1
  have tp := hs.totals _ hv
  obtain ⟨a,_⟩ := midpoint_supply w.toResidence hp w.he w.hm tp
  have gp := one_pos.trans_le (magnify_one hk)
  refine ⟨⟨w.toResidence,hs,hp,hv,w.hm,ln,fl,?_⟩,?_⟩
  · exact residence_cap w.toResidence w.he w.hm w.supply hp tp
  rcases w.small with sm|sm
  · left
    have b : v 0+P*L ≤ P*((2*SlowCore.speed k E R+m)*E) := by
      linarith only [a,mul_le_mul_of_nonneg_left le w.pp.le]
    linarith only [sm,mul_le_mul_of_nonneg_left b (mul_pos gp (hk 8)).le]
  let C := SlowCore.capacity k E R
  have cn := cap_pos hk w.he w.hr
  have ot := one_div_pos.mpr (hk 10)
  let D := max (4*(P+1/k 10)) (16*(1/k 10))
  rcases le_total (v 0) (D*C) with low|big
  · left
    have b : v 0+P*L ≤ (P+D)*C := by
      linarith only [low,mul_le_mul_of_nonneg_left cl w.pp.le]
    unfold C D at b
    linarith only [sm,mul_le_mul_of_nonneg_left b (mul_pos gp (hk 8)).le]
  right
  have bp : 4*(P+1/k 10)*SlowCore.capacity k E R ≤ v 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) cn.le).trans big
  have bo : 16*(1/k 10)*SlowCore.capacity k E R ≤ v 0 :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) cn.le).trans big
  have h := hp.2 7
  have y := hp.2 6
  simp [envz_field] at h y
  have rem : k 10*v 7 ≤ SlowCore.capacity k E R := by
    linarith only [h,y,SlowCore.flux hk w.hm hs hv,mul_nonneg w.hm (n 6).le,mul_nonneg w.hm (n 7).le]
  have occ : 16*v 7 ≤ v 0 := by
    have eq : 1/k 10*(k 10*v 7) = v 7 := by rw [← mul_assoc,one_div_mul_cancel (hk 10).ne',one_mul]
    linarith only [mul_le_mul_of_nonneg_left rem ot.le,bo,eq,mul_pos w.pp cn]
  have mO : 2*m ≤ k 10 := by
    have p := speed_pos hk w.he w.hr
    have two : 2 ≤ magnify k := by
      unfold magnify Cut.factor
      linarith only [(Critical.coeff hk).1,(Critical.coeff hk).2.2.1]
    have l : 1/k 10*(2*m) ≤ 1 := by
      linarith only [w.supply,mul_le_mul_of_nonneg_right two (mul_nonneg ot.le w.hm),
        mul_pos (mul_pos gp (add_pos w.pt ot)) p,mul_nonneg (mul_pos gp w.pt).le w.hm]
    rwa [one_div,inv_mul_eq_div,div_le_one (hk 10)] at l
  refine ⟨?_,by linarith only [occ,n 7],?_⟩
  · linarith only [bp,mul_le_mul_of_nonneg_left cl (add_pos w.pp ot).le,mul_pos ot cn]
  apply le_of_mul_le_mul_right _ (n 0)
  linarith only [h,mul_le_mul_of_nonneg_left occ (add_pos (hk 9) (hk 10)).le,
    mul_le_mul_of_nonneg_right mO (n 7).le,mul_pos (hk 9) (n 7),mul_pos (hk 10) (n 7)]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.midpoint_window
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
