import NetSlowCoreCeiling
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}

open Critical.Cut
theorem low (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R)
    (flux : ∀ S, Core k m E R S → ∀ z ∈ S, k 7*z 5 ≤ P)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pw : 0 < w)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (pt : 0 < t) (pq : 0 < q) (tb : t ≤ b)
    (safe : 2*q*(b+g+d+f) ≤ 1) (exit : 2*q ≤ k 6+k 7 ∨ (2*w ≤ t ∧ 2*q ≤ k 5*(R-E-headroom k ρ)))
    (slow : w ≤ t ∨ 2*w*k 5*(R+E) ≤ t*(k 6+k 7))
    (j1 : 2*(b+g)*k 7 ≤ q*w) (j2 : 4*t*k 7 ≤ q*w) (o : 4*t*k 10 ≤ q*b)
    (one : ρ ≤ 1) (limited : k 8*(m*E) ≤ ρ) (weak : k 8*P ≤ ρ)
    (cap : 2*(2*(b+g+d)+f)*(b+g+d+f)*(2*(b+g))*ρ ≤ q*t*(b+g+d)) :
    ClassGlobal k m E R := by
  apply class_global hk he hr hm hy
  intro S hs hw
  have out := capped hk he hm (limited.trans one) (weak.trans one) hs hw (flux S hs)
  rw [show headroom k 1 = ceiling k by unfold headroom; ring] at out
  have sharp := capped hk he hm limited weak hs hw (flux S hs)
  refine SlowCore.collapse hk he hr hm hs (SlowCore.graph (t := t) hs hm pq pb pg pd pf pw ?_) hw
  intro x hx p hp
  have free (z : Species) (hz : z ∈ S) : R-E-headroom k ρ ≤ z 4+z 3 := by
    have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
    have r : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
    have n := hs.nonneg z hz
    linarith only [a,r,sharp z hz,n 0,n 1,n 2,n 3]
  have eff : 2*q ≤ k 6+k 7 ∨ (2*w ≤ t ∧ 2*q ≤ k 5*(x 4+p 3+p 4+x 3)/2) := by
    refine exit.imp_right fun e => ⟨e.1,?_⟩
    linarith only [e.2,mul_le_mul_of_nonneg_left (free x hx) (hk 5).le,
      mul_le_mul_of_nonneg_left (free p hp) (hk 5).le]
  apply forces (le_refl q) hk hs hx hp pb pg pd pf pw hf hd hg hb pt pq tb safe eff slow j1 j2 o (out p hp)
  have h := load_bound (H := ceiling k) hk he hm hs hw (flux S hs)
    pb pg pd pf (le_refl (0:ℝ)) (by simpa using hf) (by simpa using hd)
    hg hb (fun z hz => by simpa using mul_nonneg pf.le (sub_nonneg.mpr (out z hz))) x hx
  simp only [zero_mul,add_zero] at h
  have u : k 8*((b+g)*m*E+(b+g)*P) ≤ 2*(b+g)*ρ := by
    linarith only [mul_le_mul_of_nonneg_left limited (add_pos pb pg).le,
      mul_le_mul_of_nonneg_left weak (add_pos pb pg).le]
  apply le_of_mul_le_mul_right _ (add_pos (add_pos pb pg) pd)
  apply le_trans _ cap
  have h8 := hk 8
  linarith only [mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ 2*(2*(b+g+d)+f)*k 8),
    mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*(2*(b+g+d)+f)*(b+g+d+f))]

#print axioms low
end SlowCore
end
end GlobalEnvZ.Crossing.Net
