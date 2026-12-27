import NetAllCaptureRows
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def total (v : Species) := v 0+v 1+v 2+v 5+v 6+v 7

theorem columns {a y r u : ℝ} (v : Species)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9) (hl : l=b+g+(b+g+d+f+1)+1) :
    sum b g d f l (major k m a y r u v) =
      l*k 5*(r*v 3+u*v 4) - (v 0+v 1+v 2+k 7*v 5+
        (k 8*a+m)*v 6+v 7) -
      (1-k 8*y*(2*f+1))*v 0 - l*k 6*v 5 - m*(sum b g d f l v-v 6) := by
  simp [sum,major]
  linear_combination -v 0*hd -v 1*hg -v 2*hb - v 7*hf - k 7*v 5*hl

theorem pools (tx : envzCons x = ![E,R]) (tp : envzCons p = ![E,R]) :
    let v : Species := fun i => |(x-p) i|
    v 3 ≤ total v ∧ v 4 ≤ total v := by
  intro v
  have a := congrFun tx 0
  have b := congrFun tp 0
  have c := congrFun tx 1
  have d := congrFun tp 1
  simp [envzCons] at a b c d
  have h (i : Fin 8) : -(v i) ≤ x i-p i ∧ x i-p i ≤ v i := abs_le.mp le_rfl
  simp only [total,v,Pi.sub_apply]
  simp only [v,Pi.sub_apply] at h
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [a,b,c,d,h 0,h 1,h 2,h 5,h 6,h 7]

theorem vanish {v : Species} (hn : ∀ i, 0 ≤ v i) (h3 : v 3 ≤ total v)
    (h4 : v 4 ≤ total v) (h : total v ≤ 0) : v = 0 := by
  unfold total at h h3 h4
  ext i
  simp only [Pi.zero_apply]
  apply le_antisymm _ (hn i)
  fin_cases i <;> simp <;> linarith [hn 0,hn 1,hn 2,hn 5,hn 6,hn 7]

#print axioms columns
#print axioms pools
end AllCapture
end
end GlobalEnvZ.Crossing.Net
