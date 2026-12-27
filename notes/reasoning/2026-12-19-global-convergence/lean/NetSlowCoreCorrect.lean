import NetSlowCorePlaneFailure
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
variable {B V β : ℝ}

def lag (b g d : ℝ) (x : Species) := read b g d 0 x

def corrected (k : Nine.Rates) (b g d β : ℝ) (x : Species) :=
  Cut.total x - β*x 7 - β*k 8*Cut.total x*lag b g d x

def tangent (k : Nine.Rates) (b g d β : ℝ) (x v : Species) :=
  Cut.total v - β*v 7 - β*k 8*(Cut.total v*lag b g d x+Cut.total x*lag b g d v)

theorem corrected_deriv {z : ℝ → Species} {v : Species} {s : ℝ}
    (dz : HasDerivAt z v s) :
    HasDerivAt (fun t => corrected k b g d β (z t)) (tangent k b g d β (z s) v) s := by
  have a (i : Fin 8) := hasDerivAt_pi.mp dz i
  have u := (a 6).add (a 7)
  have l := ((((a 0).const_mul (b+g+d)).add ((a 1).const_mul (b+g))).add
    ((a 2).const_mul b)).add ((a 7).const_mul (b+g+d+0))
  unfold corrected tangent Cut.total lag read
  simp only [mul_assoc (β*k 8)]
  exact (u.sub ((a 7).const_mul β)).sub ((u.mul l).const_mul (β*k 8))

theorem lag_drift (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) :
    lag b g d (velocity k m E R x) =
      (b+g)*(k 7*x 5+m*E)-x 0-m*lag b g d x := by
  simp [lag,read,velocity,envz_field]
  linear_combination -x 0*hd -x 1*hg -x 2*hb

def pooled (k : Nine.Rates) (m : ℝ) (x : Species) := k 7*x 5-k 10*x 7-m*Cut.total x

def remainder (k : Nine.Rates) (m b g d : ℝ) (x : Species) :=
  k 8*(x 0*x 7-pooled k m x*lag b g d x)

theorem corrected_drift (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g)
    (be : β*(k 9+k 10)=k 10) :
    tangent k b g d β x (velocity k m E R x) =
      k 7*x 5-m*corrected k b g d β x-β*k 8*Cut.total x*(b+g)*(k 7*x 5+m*E)+
        β*remainder k m b g d x := by
  have e : Cut.total (velocity k m E R x) = pooled k m x := by
    simp [velocity,envz_field,Cut.total,pooled]
    ring
  unfold tangent
  rw [lag_drift hd hg hb,e]
  simp [corrected,remainder,pooled,velocity,envz_field,Cut.total]
  linear_combination x 7*be

#print axioms corrected_deriv
#print axioms corrected_drift
end SlowCore
end
end GlobalEnvZ.Crossing.Net
