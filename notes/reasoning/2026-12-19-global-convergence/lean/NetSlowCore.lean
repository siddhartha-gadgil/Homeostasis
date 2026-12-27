import NetJointStockGlobal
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

def size (x : Species) := |x 0|+|x 1|+|x 2|+|x 7|

def read (b g d f : ℝ) (x : Species) :=
  (b+g+d)*x 0+(b+g)*x 1+b*x 2+(b+g+d+f)*x 7

def width (b g d f : ℝ) (x : Species) := read b g d f (fun i => |x i|)

def support (b g d f : ℝ) (x v : Species) := read b g d f (fun i => sg (x i)*v i)

theorem size_pos (x : Species) : 0 ≤ size x := by unfold size; positivity

theorem sandwich (_pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (x : Species) :
    b*size x ≤ width b g d f x ∧ width b g d f x ≤ (b+g+d+f)*size x := by
  unfold width read size
  constructor
  · linarith only [mul_nonneg (add_pos pg pd).le (abs_nonneg (x 0)),
      mul_nonneg pg.le (abs_nonneg (x 1)),mul_nonneg (add_pos (add_pos pg pd) pf).le (abs_nonneg (x 7))]
  linarith only [mul_nonneg pf.le (abs_nonneg (x 0)),mul_nonneg (add_pos pd pf).le (abs_nonneg (x 1)),
    mul_nonneg (add_pos (add_pos pg pd) pf).le (abs_nonneg (x 2))]

theorem touch (x : Species) : support b g d f x x = width b g d f x := by
  simp [support,width,read,AllCapture.hit]

theorem below (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (x v : Species) :
    |support b g d f x v| ≤ width b g d f v := by
  have le (z : Species) : support b g d f x z ≤ width b g d f z := by
    unfold support width read
    gcongr <;> apply under
  apply abs_le.mpr
  refine ⟨?_,le v⟩
  have e := le (-v)
  simp [support,width,read] at e ⊢
  linarith only [e]

theorem read_deriv {z : ℝ → Species} {v : Species} (h : HasDerivAt z v 0) :
    HasDerivAt (fun s => read b g d f (z s)) (read b g d f v) 0 := by
  have a (i : Fin 8) := hasDerivAt_pi.mp h i
  exact ((((a 0).const_mul (b+g+d)).add ((a 1).const_mul (b+g))).add
    ((a 2).const_mul b)).add ((a 7).const_mul (b+g+d+f))

theorem support_deriv {z : ℝ → Species} {v : Species} (x : Species) (h : HasDerivAt z v 0) :
    HasDerivAt (fun s => support b g d f x (z s)) (support b g d f x v) 0 := by
  apply read_deriv (z := fun s i => sg (x i)*z s i)
  exact hasDerivAt_pi.mpr (fun i => (hasDerivAt_pi.mp h i).const_mul _)

#print axioms support_deriv
end SlowCore
end
end GlobalEnvZ.Crossing.Net
