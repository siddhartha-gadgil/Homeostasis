import NetSlowCoreAnyLow
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

theorem any_high (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9)
    (pq : 0 < q) (one : q ≤ 1) (qm : q ≤ m)
    (small : k 8*E*k 7*(2*f+1) ≤ q)
    (gap : top b g d f*(b+g+top b g d f)*k 7 < q*min b f) :
    ClassGlobal k m E R := by
  have pm := pq.trans_le qm
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk pm he hr
  have h := Dose.balances hp
  have tp := Critical.equilibrium_totals pm _ hp.2
  have a : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun tp 0
  have c : p 5 ≤ E := by linarith only [a,hp.1 0,hp.1 1,hp.1 2,hp.1 3,hp.1 7]
  have y : q*p 6 ≤ k 7*E := by
    linarith only [h.output,mul_le_mul_of_nonneg_left c (hk 7).le,
      mul_le_mul_of_nonneg_right qm (hp.1 6).le,mul_pos pm (hp.1 7),mul_pos (hk 10) (hp.1 7)]
  refine high hk he hr pm pb pg pd pf hd hg hb hf hp pq ?_ one ?_ ?_
  · apply le_of_mul_le_mul_left _ pq
    linarith only [small,mul_le_mul_of_nonneg_left y (mul_pos (hk 8) (by positivity : 0 < 2*f+1)).le]
  · have pw : 0 < top b g d f := by unfold top; positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) gap
  intro S hs z hz
  exact qm.trans (le_add_of_nonneg_left (mul_nonneg (hk 8).le (hs.nonneg z hz 0)))

#print axioms any_high
end SlowCore
end
end GlobalEnvZ.Crossing.Net
