import NetSlowCoreCollapse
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

theorem c_row (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S) :
    let z := x-p
    let v := vel k m E R x p
    sg (z 5)*v 5+(k 6+k 7+m+k 5*(x 4+p 3))*|z 5| ≤
      k 5*(x 4+p 3)*max (size z) |Cut.total z| := by
  intro z v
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
  have neg := (AllCapture.under (z 5) (-(z 0+z 1+z 2+z 7))).trans
    (sz.trans (le_max_left (size z) |Cut.total z|))
  have out := AllCapture.under (z 5) (-Cut.total z)
  rw [abs_neg] at out
  have pos := out.trans (le_max_right (size z) |Cut.total z|)
  rw [← AllCapture.hit]
  linarith only [congrArg (fun q => sg (z 5)*q) eq,
    mul_le_mul_of_nonneg_left neg (mul_nonneg (hk 5).le (hs.nonneg x hx 4)),
    mul_le_mul_of_nonneg_left pos (mul_nonneg (hk 5).le (hs.nonneg p hp 3))]

theorem c_row_alt (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S) :
    let z := x-p
    let v := vel k m E R x p
    sg (z 5)*v 5+(k 6+k 7+m+k 5*(p 4+x 3))*|z 5| ≤
      k 5*(p 4+x 3)*max (size z) |Cut.total z| := by
  intro z v
  have a : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
  have u : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun (hs.totals p hp) 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun (hs.totals x hx) 1
  have s : p 4+p 5+p 6+p 7 = R := congrFun (hs.totals p hp) 1
  have eq : v 5+(k 6+k 7+m+k 5*(p 4+x 3))*z 5 =
      k 5*p 4*(-(z 0+z 1+z 2+z 7))+k 5*x 3*(-Cut.total z) := by
    simp [v,vel,velocity,envz_field,z,Cut.total]
    linear_combination k 5*p 4*(a-u) + k 5*x 3*(r-s)
  have sz : |-(z 0+z 1+z 2+z 7)| ≤ size z := by
    rw [abs_neg]
    unfold size
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have neg := (AllCapture.under (z 5) (-(z 0+z 1+z 2+z 7))).trans
    (sz.trans (le_max_left (size z) |Cut.total z|))
  have out := AllCapture.under (z 5) (-Cut.total z)
  rw [abs_neg] at out
  have pos := out.trans (le_max_right (size z) |Cut.total z|)
  rw [← AllCapture.hit]
  linarith only [congrArg (fun q => sg (z 5)*q) eq,
    mul_le_mul_of_nonneg_left neg (mul_nonneg (hk 5).le (hs.nonneg p hp 4)),
    mul_le_mul_of_nonneg_left pos (mul_nonneg (hk 5).le (hs.nonneg x hx 3))]

theorem c_bound (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S)
    (pw : 0 < w) (exit : 2*q ≤ k 6+k 7 ∨ (2*w ≤ t ∧ 2*q ≤ k 5*(x 4+p 3+p 4+x 3)/2))
    (slow : w ≤ t ∨ 2*w*k 5*(R+E) ≤ t*(k 6+k 7))
    (bound : t*max (size (x-p)) |Cut.total (x-p)| ≤ w*|(x-p) 5|) :
    let z := x-p
    w*(sg (z 5)*vel k m E R x p 5)+m*|w*z 5| ≤ -q*|w*z 5| := by
  intro z
  let D := max (size z) |Cut.total z|
  have pn := hs.nonneg p hp
  have xn := hs.nonneg x hx
  have pd : 0 ≤ D := (size_pos z).trans (le_max_left _ _)
  have pb := mul_nonneg (hk 5).le (add_nonneg (xn 4) (pn 3))
  have a := mul_le_mul_of_nonneg_left (c_row hk hs hx hp) pw.le
  rcases exit with exit|⟨wt,fast⟩
  swap
  · rw [abs_mul,abs_of_pos pw]
    change t*D ≤ w*|z 5| at bound
    have cmp : 2*D ≤ |z 5| := by
      apply le_of_mul_le_mul_left _ pw
      linarith only [bound,mul_le_mul_of_nonneg_right wt pd]
    have alt := mul_le_mul_of_nonneg_left (c_row_alt hk hs hx hp) pw.le
    have pb' := mul_nonneg (hk 5).le (add_nonneg (pn 4) (xn 3))
    unfold D z at *
    linarith only [a,alt,mul_le_mul_of_nonneg_left cmp (mul_nonneg pw.le pb),
      mul_le_mul_of_nonneg_left cmp (mul_nonneg pw.le pb'),
      mul_le_mul_of_nonneg_right fast (mul_nonneg pw.le (abs_nonneg ((x-p) 5))),
      mul_nonneg (add_pos (hk 6) (hk 7)).le (mul_nonneg pw.le (abs_nonneg ((x-p) 5)))]
  have ex := mul_le_mul_of_nonneg_right exit (mul_nonneg pw.le (abs_nonneg (z 5)))
  rw [abs_mul,abs_of_pos pw]
  change t*D ≤ w*|z 5| at bound
  rcases slow with h|h
  · have cmp : D ≤ |z 5| := le_of_mul_le_mul_left
      ((mul_le_mul_of_nonneg_right h pd).trans bound) pw
    unfold D z at *
    linarith only [a,ex,mul_le_mul_of_nonneg_left cmp (mul_nonneg pw.le pb),
      mul_nonneg (add_pos (hk 6) (hk 7)).le (mul_nonneg pw.le (abs_nonneg ((x-p) 5)))]
  have e : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun (hs.totals p hp) 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun (hs.totals x hx) 1
  have lim : x 4+p 3 ≤ R+E := by linarith [pn 0,pn 1,pn 2,pn 5,pn 7,xn 5,xn 6,xn 7]
  have cp := (mul_le_mul_of_nonneg_left lim (mul_pos (mul_pos two_pos pw) (hk 5)).le).trans h
  have cp' := mul_le_mul_of_nonneg_right cp pd
  have bnd := mul_le_mul_of_nonneg_left bound (add_pos (hk 6) (hk 7)).le
  unfold D z at *
  linarith only [a,ex,cp',bnd,mul_nonneg (mul_nonneg pw.le pb) (abs_nonneg ((x-p) 5))]

#print axioms c_bound
end SlowCore
end
end GlobalEnvZ.Crossing.Net
