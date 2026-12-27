import NetJointStockPeak
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}
theorem peak {I : ℝ} (hk : ∀ j, 0 < k j) (hm : 0 ≤ m) (hs : Core k m E I S) (hx : x ∈ S)
    (out : ∀ z ∈ S, z 6 ≤ R)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*R*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hl : k 7*l=1) :
    (b+g+d)*x 0 ≤ (b+g+d+f+l)*((b+g)*m*E+(b+g+l)*k 5*E*I) := by
  obtain ⟨z,hz,hx',eq⟩ := WeakCapture.maximum hs hx b g d f l
  rw [WeakCapture.balance hf hd hg hb hl] at eq
  have hn := hs.nonneg z hz
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have u : z 4+z 5+z 6+z 7 = I := congrFun (hs.totals z hz) 1
  obtain ⟨lo,hi⟩ := sandwich pb pg pd pf pl hn
  apply ((sandwich pb pg pd pf pl (hs.nonneg x hx)).1.trans (hx'.trans hi)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p3 : z 3 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
  have p4 : z 4 ≤ I := by linarith [hn 5,hn 6,hn 7]
  have p6 : 0 ≤ R-z 6 := sub_nonneg.mpr (out z hz)
  have nz := (mul_nonneg (by positivity : 0 ≤ b+g+d) (hn 0)).trans lo
  have bound := mul_le_mul_of_nonneg_left (mul_le_mul p3 p4 (hn 4) ((hn 3).trans p3))
    (mul_pos (add_pos (add_pos pb pg) pl) (hk 5)).le
  unfold WeakCapture.mass
  linarith only [eq,bound,mul_nonneg hm nz,
    mul_nonneg (mul_nonneg (mul_pos (hk 8) pf).le (hn 0)) p6,
    mul_nonneg (mul_pos (hk 6) (add_pos (add_pos pb pg) pl)).le (hn 5)]

theorem test {I : ℝ} (pr : 0 < R) (hk : ∀ j, 0 < k j) (he : 0 < E) (hr : 0 < I) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < I)
    (out : ∀ S, Core k m E I S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) → ∀ z ∈ S, z 6 ≤ R)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*R*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hl : k 7*l=1)
    (small : WeakCapture.estimate b g d f l k m E I < Cut.limit k (fraction k R)) :
    ClassGlobal k m E I := by
  apply class_global hk he hr hm hy
  intro S hs hw
  have bu := budget hk pr
  obtain ⟨hc,_,h⟩ := feedback hk bu.pos
  have y := out S hs hw
  apply collapse hk he hr hm bu hc hs y _ hw
  intro x hx
  apply h
  apply lt_of_le_of_lt _ small
  have hn := hs.nonneg x hx
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  have p3 : x 3 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
  unfold P WeakCapture.estimate
  apply add_le_add (mul_le_mul_of_nonneg_left p3 (hk 5).le)
  apply mul_le_mul_of_nonneg_left _ (hk 8).le
  rw [le_div_iff₀ (by positivity : 0 < b+g+d),mul_comm]
  exact JointStock.peak hk hm hs hx y pb pg pd pf pl hf hd hg hb hl

#print axioms test
end JointStock
end
end GlobalEnvZ.Crossing.Net
