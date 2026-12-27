import NetWeakCaptureBound
import LeanTheory.Design.EnvZScarceSensor
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace WeakCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def estimate (b g d f l : ℝ) (k : Nine.Rates) (m E R : ℝ) :=
  k 5*E+k 8*((b+g+d+f+l)*((b+g)*m*E+(b+g+l)*k 5*E*R)/(b+g+d))

theorem test {I : ℝ} (hi : I ≤ R) (hk : ∀ j, 0 < k j) (he : 0 < E) (hr : 0 < I) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < I)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*R*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hl : k 7*l=1)
    (small : estimate b g d f l k m E R < Cut.limit k (fraction k R)) :
    ClassGlobal k m E I := by
  apply class_global hk he hr hm hy
  intro S hs hw
  have bu := budget hk (hr.trans_le hi)
  obtain ⟨hc,_,h⟩ := feedback hk bu.pos
  have y (x : Species) (hx : x ∈ S) : x 6 ≤ R := by
    have u : x 4+x 5+x 6+x 7 = I := congrFun (hs.totals x hx) 1
    have hn := hs.nonneg x hx
    linarith [hn 4,hn 5,hn 7]
  apply collapse hk he hr hm bu hc hs y _ hw
  intro x hx
  apply h
  apply lt_of_le_of_lt _ small
  have hn := hs.nonneg x hx
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  have p3 : x 3 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
  unfold P estimate
  apply add_le_add (mul_le_mul_of_nonneg_left p3 (hk 5).le)
  apply mul_le_mul_of_nonneg_left _ (hk 8).le
  rw [le_div_iff₀ (by positivity : 0 < b+g+d),mul_comm]
  exact peak hi hk hm hs hx pb pg pd pf pl hf hd hg hb hl

#print axioms test
end WeakCapture
end
end GlobalEnvZ.Crossing.Net
