import NetSlowCorePlane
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

theorem plane_c (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S)
    (pt : 0 < t) (pd : 0 ≤ D)
    (slow : 4*(k 6+k 7+2*k 5*(R+E)) ≤ q)
    (small : t*size (x-p) ≤ D) (u0 : t*|Cut.total (x-p)| ≤ D) (c0 : t*|(x-p) 5| ≤ D) :
    |t*(vel k m E R x p 5+m*(x-p) 5)| ≤ q/4*D := by
  let z := x-p
  let v := vel k m E R x p
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  have u : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun (hs.totals p hp) 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun (hs.totals x hx) 1
  have s : p 4+p 5+p 6+p 7 = R := congrFun (hs.totals p hp) 1
  have eq : v 5+(k 6+k 7+m+k 5*(x 4+p 3))*z 5 =
      k 5*x 4*(-(z 0+z 1+z 2+z 7))+k 5*p 3*(-Cut.total z) := by
    simp [v,vel,velocity,envz_field,z,Cut.total]
    linear_combination k 5*x 4*(a-u) + k 5*p 3*(r-s)
  have sz : |-(z 0+z 1+z 2+z 7)| ≤ size z := by
    rw [abs_neg]
    unfold size
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have xn := hs.nonneg x hx
  have pn := hs.nonneg p hp
  have lim : x 4+p 3 ≤ R+E := by linarith only [r,u,pn 0,pn 1,pn 2,pn 5,pn 7,xn 5,xn 6,xn 7]
  have h5 := hk 5
  have slow' : 4*(k 6+k 7+2*k 5*(x 4+p 3)) ≤ q := by
    linarith only [slow,mul_le_mul_of_nonneg_left lim h5.le]
  have e : t*(v 5+m*z 5) =
      k 5*x 4*(t*(-(z 0+z 1+z 2+z 7)))+k 5*p 3*(t*(-Cut.total z))-
      (k 6+k 7+k 5*(x 4+p 3))*(t*z 5) := by linear_combination t*eq
  change |t*(v 5+m*z 5)| ≤ _
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have n := mul_nonneg h5.le (xn 4)
  have l := mul_nonneg h5.le (pn 3)
  have o := add_nonneg (add_pos (hk 6) (hk 7)).le (mul_nonneg h5.le (add_nonneg (xn 4) (pn 3)))
  rw [abs_mul,abs_of_nonneg n,abs_mul (k 5*p 3),abs_of_nonneg l,
    abs_mul (k 6+k 7+_),abs_of_nonneg o,abs_mul t,abs_mul t,abs_mul t,abs_of_pos pt,abs_neg (Cut.total z)]
  change t*size z ≤ D at small
  change t*|Cut.total z| ≤ D at u0
  change t*|z 5| ≤ D at c0
  linarith only [mul_le_mul_of_nonneg_right slow' pd,mul_le_mul_of_nonneg_left c0 o,
    mul_le_mul_of_nonneg_left u0 l,mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left sz pt.le).trans small) n]

#print axioms plane_c
end SlowCore
end
end GlobalEnvZ.Crossing.Net
