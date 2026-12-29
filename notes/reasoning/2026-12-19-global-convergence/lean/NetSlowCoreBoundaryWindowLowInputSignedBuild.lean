import NetSlowCoreBoundaryWindowLowInputSignedClock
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

theorem signed_build (w : SignedClock k E R P T) (hm : 0 < m)
    (mild : m ≤ 8*SlowCore.speed k E R)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (hv : v ∈ S)
    (bd : ∀ z ∈ S, |z 5-v 5| ≤ M) (mp : 0 ≤ M) (slow : 1000*T*k 7 ≤ 1) :
    ∃ a b, Readout k m E R M a b S v := by
  obtain small := signed_small w hm mild hp tp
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
    unfold mobile at small
    linarith only [high,tr,small,n 1,n 2,n 6,n 7,
      mul_le_mul_of_nonneg_right tau (n 2).le,mul_le_mul_of_nonneg_right be (n 7).le,
      mul_le_mul_of_nonneg_right w.ratio_le (add_pos (n 0) (n 7)).le]
  let a := v 6/Growth.Y k
  have ap : 0 ≤ a := (div_pos (n 6) (Growth.Y_pos hk)).le
  have al : a ≤ 1 := (div_le_one (Growth.Y_pos hk)).mpr cap
  let b := (1-a)*k 7/(k 6+k 7+k 5*v 3)
  have p := add_pos (add_pos (hk 6) (hk 7)) (mul_pos (hk 5) (n 3))
  have bn : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr al) (hk 7).le) p.le
  have bu : b ≤ 1 := (div_le_one p).mpr (by
    linarith only [mul_nonneg ap (hk 7).le,hk 6,mul_pos (hk 5) (n 3)])
  have fac : Cut.factor k ≤ 3 := by
    unfold Cut.factor
    linarith only [w.ratio_le,be]
  refine ⟨a,b,hk,hm,hs,hp,tp,mp,⟨ap,al⟩,div_mul_cancel₀ _ (Growth.Y_pos hk).ne',
    ⟨bn,bu⟩,div_mul_cancel₀ _ p.ne',.inl fac,?_⟩
  obtain ⟨_,j,r⟩ := w.times hm mild
  obtain ⟨_,l,o,g⟩ := rest_gain w.toClock hp w.he hm.le j r
  have f : Rest k m E R P T (k 7*M) (M+R) S v := by
    refine ⟨w.toClock,hs,hp,hv,mul_nonneg (hk 7).le mp,add_nonneg mp w.hr.le,
      ?_,?_,?_,hm.le,l,o,g⟩
    · linarith only [mul_le_mul_of_nonneg_right slow mp,w.hr]
    · intro z hz
      rw [abs_mul,abs_of_pos (hk 7)]
      exact mul_le_mul_of_nonneg_left (bd z hz) (hk 7).le
    intro z hz
    have tr : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals _ hz) 1
    have tv : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    have nz := hs.nonneg _ hz
    have y : |z 6-v 6| ≤ M+R := by
      rw [abs_le]
      constructor <;> linarith only [mp,tr,tv,nz 4,nz 5,nz 6,nz 7,n 4,n 5,n 6,n 7]
    apply (mul_le_mul_of_nonneg_left y (one_div_pos.mpr (hk 10)).le).trans
    have t : 1000 ≤ k 10*T := w.exit.trans (mul_le_mul_of_nonneg_left w.bounds.1 (hk 10).le)
    have h := hk 10
    field_simp
    linarith only [mul_le_mul_of_nonneg_right t (add_nonneg mp w.hr.le)]
  intro z hz i hi
  linarith only [oriented_sensor f w.he hm fac hz i hi,mul_le_mul_of_nonneg_right slow mp,mp]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.signed_build
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
