import NetSlowCorePool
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

set_option maxHeartbeats 1800000 in
theorem any_low (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (eh : h = m+k 7)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (cost : (b+g+d+f)*(b+g) ≤ b*C)
    (pl : 0 < lo) (l : lo ≤ k 5*E) (pD : 0 < D) (small : 2*D*h ≤ 1) (sq : 4*lo*D*D*h ≤ 1)
    (reserve : 2*q ≤ lo*(D-C)) (supply : k 8*E*h ≤ 1)
    (pT : 0 < T) (pq : 0 < q) (tb : T*h ≤ b) (qQ : q*h ≤ Q)
    (safe : 2*Q*(b+g+d+f) ≤ 1) (j1 : 4*(b+g) ≤ Q*T) (j2 : 8 ≤ q)
    (o : 4*T*k 10 ≤ q*b) (feed : 2*(2*(b+g+d)+f)*(k 8*E)*C ≤ Q*T) :
    ClassGlobal k m E R := by
  have ph : 0 < h := eh.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have j : k 7 ≤ h := by linarith only [hm,eh]
  have p := mul_pos (hk 8) he
  have ml : k 8*(m*E) ≤ 1 := by
    linarith only [supply,mul_le_mul_of_nonneg_left (show m ≤ h by linarith only [eh,hk 7]) p.le]
  have jl : k 8*capacity k E R ≤ 1 := by
    have u : capacity k E R ≤ k 7*E :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 7).le)
    linarith only [supply,mul_le_mul_of_nonneg_left j p.le,mul_le_mul_of_nonneg_left u (hk 8).le]
  apply class_global hk he hr hm hy
  intro S hs hw
  have out := capped hk he hm ml jl hs hw (fun _ hx => flux hk hm hs hx)
  rw [show headroom k 1 = ceiling k by unfold headroom; ring] at out
  have mob (x) (hx : x ∈ S) := mobile_upper hk hm he hs hx eh pb pg pd pf hf hd hg hb cost out
  have free (x) (hx : x ∈ S) := free_floor hk hm he hs hx eh pl l pD small sq reserve (mob x hx)
  have pt := mul_pos pT ph
  have pw := half_pos pt
  refine SlowCore.collapse hk he hr hm hs
    (SlowCore.graph (t := T*h) hs hm (mul_pos pq ph) pb pg pd pf pw ?_) hw
  intro x hx y hy'
  refine forces qQ hk hs hx hy' pb pg pd pf pw hf hd hg hb pt (mul_pos pq ph) tb safe
    (Or.inr ⟨by linarith only,by linarith only [free x hx,free y hy']⟩)
    (Or.inl (half_le_self pt.le)) ?_ ?_ ?_ (out y hy') ?_
  · linarith only [mul_le_mul_of_nonneg_right j1 ph.le,mul_le_mul_of_nonneg_left j (add_pos pb pg).le]
  · linarith only [mul_le_mul_of_nonneg_right j2 (mul_pos pt ph).le,mul_le_mul_of_nonneg_left j pt.le]
  · linarith only [mul_le_mul_of_nonneg_right o ph.le]
  have nx := hs.nonneg x hx
  have a : x 0 ≤ C*h*E := by
    apply le_trans _ (mob x hx)
    unfold mobile
    linarith only [nx 1,nx 2,nx 7]
  linarith only [mul_le_mul_of_nonneg_right feed ph.le,
    mul_le_mul_of_nonneg_left a (show 0 ≤ 2*(2*(b+g+d)+f)*k 8 by have := hk 8; positivity)]

#print axioms any_low
end SlowCore
end
end GlobalEnvZ.Crossing.Net
