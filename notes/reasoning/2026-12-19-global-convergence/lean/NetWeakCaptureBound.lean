import NetWeakCapture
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

def mass (x : Species) := x 0+x 1+x 2+x 5+x 7

theorem sandwich (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hn : 0 ≤ x) :
    (b+g+d)*x 0 ≤ stock b g d f l x ∧
    stock b g d f l x ≤ (b+g+d+f+l)*mass x := by
  unfold stock mass
  have lo : 0 ≤ (b+g)*x 1+b*x 2+(b+g+l)*x 5+(b+g+d+f)*x 7 := by
    have h1 : 0 ≤ x 1 := hn 1
    have h2 : 0 ≤ x 2 := hn 2
    have h5 : 0 ≤ x 5 := hn 5
    have h7 : 0 ≤ x 7 := hn 7
    positivity
  constructor
  · linarith only [lo]
  linarith only [mul_nonneg (add_pos pf pl).le (hn 0),
    mul_nonneg (add_pos (add_pos pd pf) pl).le (hn 1),
    mul_nonneg (add_pos (add_pos (add_pos pg pd) pf) pl).le (hn 2),
    mul_nonneg (add_pos pd pf).le (hn 5),mul_nonneg pl.le (hn 7)]

theorem peak {I : ℝ} (hi : I ≤ R) (hk : ∀ j, 0 < k j) (hm : 0 ≤ m) (hs : Core k m E I S) (hx : x ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*R*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hl : k 7*l=1) :
    (b+g+d)*x 0 ≤ (b+g+d+f+l)*((b+g)*m*E+(b+g+l)*k 5*E*R) := by
  obtain ⟨z,hz,hx',eq⟩ := maximum hs hx b g d f l
  rw [balance hf hd hg hb hl] at eq
  have hn := hs.nonneg z hz
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have u : z 4+z 5+z 6+z 7 = I := congrFun (hs.totals z hz) 1
  obtain ⟨lo,hi⟩ := sandwich pb pg pd pf pl hn
  apply ((sandwich pb pg pd pf pl (hs.nonneg x hx)).1.trans (hx'.trans hi)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have p3 : z 3 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
  have p4 : z 4 ≤ R := by linarith [hn 5,hn 6,hn 7]
  have p6 : 0 ≤ R-z 6 := by linarith [hn 4,hn 5,hn 7]
  have nz := (mul_nonneg (by positivity : 0 ≤ b+g+d) (hn 0)).trans lo
  have bound := mul_le_mul_of_nonneg_left (mul_le_mul p3 p4 (hn 4) ((hn 3).trans p3))
    (mul_pos (add_pos (add_pos pb pg) pl) (hk 5)).le
  unfold mass
  linarith only [eq,bound,mul_nonneg hm nz,
    mul_nonneg (mul_nonneg (mul_pos (hk 8) pf).le (hn 0)) p6,
    mul_nonneg (mul_pos (hk 6) (add_pos (add_pos pb pg) pl)).le (hn 5)]

#print axioms peak
end WeakCapture
end
end GlobalEnvZ.Crossing.Net
