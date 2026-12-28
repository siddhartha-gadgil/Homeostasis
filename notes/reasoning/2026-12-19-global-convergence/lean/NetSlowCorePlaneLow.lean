import NetSlowCorePlaneGraph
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
theorem plane_low (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) (eh : h = m+k 7)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (cost : (b+g+d+f)*(b+g) ≤ b*C)
    (slow : ∀ x ∈ S, ∀ p ∈ S, 4*(k 6+k 7+2*k 5*(x 4+p 3)) ≤ Q) (supply : k 8*E*h ≤ 1)
    (pT : 0 < T) (pQ : 0 < Q) (tb : T*h ≤ b)
    (safe : 2*Q*(b+g+d+f) ≤ 1) (j1 : 2*(b+g) ≤ Q*T) (j2 : 8*k 7 ≤ Q)
    (o : 8*(T*h)*k 10 ≤ Q*b) (feed : 2*(2*(b+g+d)+f)*(k 8*E)*C ≤ Q*T) :
    PlaneBound S (T*h/b) := by
  have ph : 0 < h := eh.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have j : k 7 ≤ h := by linarith only [hm,eh]
  have p := mul_pos (hk 8) he
  have ml : k 8*(m*E) ≤ 1 := by
    linarith only [supply,mul_le_mul_of_nonneg_left (show m ≤ h by linarith only [eh,hk 7]) p.le]
  have jl : k 8*capacity k E R ≤ 1 := by
    have u : capacity k E R ≤ k 7*E :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 7).le)
    linarith only [supply,mul_le_mul_of_nonneg_left j p.le,mul_le_mul_of_nonneg_left u (hk 8).le]
  have out := capped hk he hm ml jl hs hw (fun _ hx => flux hk hm hs hx)
  rw [show headroom k 1 = ceiling k by unfold headroom; ring] at out
  have mob (x) (hx : x ∈ S) := mobile_upper hk hm he hs hx eh pb pg pd pf hf hd hg hb cost out
  have pt := mul_pos pT ph
  apply plane_bound hs hm pQ pb pg pd pf pt
  intro x hx y hy'
  refine plane_forces hk hs hx hy' pb pg pd pf hf hd hg hb pt pQ tb safe (slow x hx y hy') ?_ j2 o (out y hy') ?_
  · linarith only [mul_le_mul_of_nonneg_right j1 ph.le,mul_le_mul_of_nonneg_left j (add_pos pb pg).le]
  have nx := hs.nonneg x hx
  have a : x 0 ≤ C*h*E := by
    apply le_trans _ (mob x hx)
    unfold mobile
    linarith only [nx 1,nx 2,nx 7]
  linarith only [mul_le_mul_of_nonneg_right feed ph.le,
    mul_le_mul_of_nonneg_left a (show 0 ≤ 2*(2*(b+g+d)+f)*k 8 by have := hk 8; positivity)]

#print axioms plane_low
end SlowCore
end
end GlobalEnvZ.Crossing.Net
