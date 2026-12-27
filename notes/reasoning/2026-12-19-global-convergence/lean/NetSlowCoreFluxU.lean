import NetSlowCoreSecant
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
variable {A K : ℝ}

def crossU (k : Nine.Rates) (m E R b g β : ℝ) :=
  2*k 7 + β*k 8*(b+g)*(k 7*E+m*E) + β*k 8*(b+g)*R*k 7

def vdot (k : Nine.Rates) (m E R b g d β : ℝ) (x : Species) :=
  tangent k b g d β x (velocity k m E R x)

set_option maxHeartbeats 1400000 in
theorem flux_u (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pβ : 0 < β)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (shift : |(corrected k b g d β x-corrected k b g d β p)-(Cut.total x-Cut.total p)| ≤
      1/2*distance x p)
    (err : |β*(remainder k m b g d x-remainder k m b g d p)| ≤ k 7/8*distance x p)
    (ord : corrected k b g d β p ≤ corrected k b g d β x) :
    vdot k m E R b g d β x-vdot k m E R b g d β p ≤
      k 7/4*(corrected k b g d β x-corrected k b g d β p)+crossU k m E R b g β*|x 5-p 5| := by
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  have r : p 4+p 5+p 6+p 7 = R := congrFun (hs.totals p hp) 1
  have nx := hs.nonneg x hx
  have np := hs.nonneg p hp
  have c : x 5 ≤ E := by linarith only [a,nx 0,nx 1,nx 2,nx 3,nx 7]
  have y : Cut.total p ≤ R := by unfold Cut.total; linarith only [r,np 4,np 5]
  have py : 0 ≤ Cut.total p := add_nonneg (np 6) (np 7)
  have w := mul_pos (mul_pos pβ (hk 8)) (add_pos pb pg)
  obtain ⟨cmp,lo⟩ := compare_plane (le_refl (1/2:ℝ)) shift
  have out := v_row hm (hk 7)
    (mul_nonneg w.le (add_nonneg (mul_nonneg (hk 7).le (nx 5)) (mul_nonneg hm he.le)))
    (mul_nonneg (mul_nonneg w.le py) (hk 7).le)
    (sub_nonneg.mpr ord) cmp (lo (sub_nonneg.mpr ord)) err
  unfold vdot crossU
  rw [corrected_drift hd hg hb be,corrected_drift hd hg hb be]
  linarith only [out,mul_le_mul_of_nonneg_right c (mul_nonneg (mul_pos w (hk 7)).le (abs_nonneg (x 5-p 5))),
    mul_le_mul_of_nonneg_right y (mul_nonneg (mul_pos w (hk 7)).le (abs_nonneg (x 5-p 5)))]

#print axioms flux_u
end SlowCore
end
end GlobalEnvZ.Crossing.Net
