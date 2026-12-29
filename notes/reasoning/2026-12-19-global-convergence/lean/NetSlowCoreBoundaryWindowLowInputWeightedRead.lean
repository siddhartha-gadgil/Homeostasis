import NetSlowCoreBoundaryWindowLowInputWeightedRest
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

set_option maxHeartbeats 2000000 in
theorem weighted_read (w : WeightedClock k E R P T H) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (f : Rest k m E R P T L (M+R) S v) (slow : 1000*T*L*H ≤ M) (mp : 0 ≤ M) :
    ∃ a b, Readout k m E R M a b S v := by
  have hs := f.core
  have hp := f.hp
  have tp := hs.totals _ f.hv
  have small := weighted_small w hm mild hp tp
  have hk := w.pos
  have n := hp.1
  have be : β k ≤ 1 := (div_le_one (add_pos (hk 9) (hk 10))).mpr (by linarith [hk 9])
  have cap : v 6 ≤ Growth.Y k := by
    by_contra! gt
    have drift := Critical.drift (m := m) (E := E) (R := R) hk v
    rw [show velocity k m E R v = 0 from funext hp.2,
      show Critical.W k 0 = 0 by simp [Critical.W]] at drift
    have high : E+R ≤ Critical.W k v := by
      by_contra! lt
      have p := mul_pos (mul_pos (Critical.coeff hk).2.2.2 (n 0)) (sub_pos.mpr gt)
      linarith only [p,drift,mul_nonneg hm.le (sub_pos.mpr lt).le]
    have tr : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    have tau : τ k ≤ 1 := (div_le_one (add_pos (hk 3) (hk 4))).mpr (by linarith [hk 4])
    unfold Critical.W at high
    have mv : 0 ≤ mobile v := by unfold mobile; linarith only [n 0,n 1,n 2,n 7]
    have mm := mul_le_mul_of_nonneg_right w.unit mv
    have nh := one_pos.trans_le w.unit
    unfold mobile at small mm
    linarith only [high,tr,small,mm,mul_pos nh (n 1),mul_pos nh (n 2),n 1,n 2,n 6,n 7,
      mul_le_mul_of_nonneg_right tau (n 2).le,mul_le_mul_of_nonneg_right be (n 7).le,
      mul_le_mul_of_nonneg_right w.ratio (add_pos (n 0) (n 7)).le]
  let a := v 6/Growth.Y k
  have ap : 0 ≤ a := (div_pos (n 6) (Growth.Y_pos hk)).le
  have al : a ≤ 1 := (div_le_one (Growth.Y_pos hk)).mpr cap
  let b := (1-a)*k 7/(k 6+k 7+k 5*v 3)
  have p := add_pos (add_pos (hk 6) (hk 7)) (mul_pos (hk 5) (n 3))
  have bn : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr al) (hk 7).le) p.le
  have bu : b ≤ 1 := (div_le_one p).mpr (by
    linarith only [mul_nonneg ap (hk 7).le,hk 6,mul_pos (hk 5) (n 3)])
  have bd (z) (hz : z ∈ S) := full_sensor f w.he (by intro e; exact (hm.ne' e).elim) hz
  have p0 := mul_nonneg w.pt.le f.ln
  have h := mul_le_mul_of_nonneg_left w.unit p0
  refine ⟨a,b,hk,hm,hs,hp,tp,mp,⟨ap,al⟩,div_mul_cancel₀ _ (Growth.Y_pos hk).ne',
    ⟨bn,bu⟩,div_mul_cancel₀ _ p.ne',.inr ?_,?_⟩
  · intro z hz
    apply (critical_compare hk (hs.totals _ hz) tp (bd z hz)).trans
    linarith only [slow,h,mp,mul_le_mul_of_nonneg_right w.weight p0]
  intro z hz i hi
  linarith only [slow,h,mp,bd z hz i hi]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.weighted_read
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
