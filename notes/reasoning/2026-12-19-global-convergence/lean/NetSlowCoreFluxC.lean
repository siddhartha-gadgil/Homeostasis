import NetSlowCoreFluxU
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

theorem flux_c {s v : ℝ} (hk : ∀ i, 0 < k i) (_he : 0 < E) (_hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S)
    (ps : 0 ≤ s) (shift : |v-(Cut.total x-Cut.total p)| ≤ s*k 7*distance x p)
    (l : size (x-p) ≤ s*k 7*distance x p)
    (small : s*k 7 ≤ 1/2) (cost : 2*(k 5*(x 4+p 3))*s ≤ 1/2) (ord : p 5 ≤ x 5) :
    velocity k m E R x 5-velocity k m E R p 5 ≤
      -(k 7/2)*(x 5-p 5)+(k 5*(R+E)+k 7/2)*|v| := by
  have a : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun (hs.totals p hp) 0
  have r : x 4+x 5+x 6+x 7 = R := congrFun (hs.totals x hx) 1
  have nx := hs.nonneg x hx
  have np := hs.nonneg p hp
  have lim : x 4+p 3 ≤ R+E := by linarith only [a,r,np 0,np 1,np 2,np 5,np 7,nx 5,nx 6,nx 7]
  have bnd := mul_le_mul_of_nonneg_left lim (hk 5).le
  have pos := mul_nonneg (hk 5).le (add_nonneg (nx 4) (np 3))
  have u : k 7 ≤ k 6+k 7+m+k 5*(x 4+p 3) := by linarith only [hk 6,hm,pos]
  have cmp := (compare_plane small shift).1
  apply le_trans _ (add_le_add (le_refl (-(k 7/2)*(x 5-p 5)))
    (mul_le_mul_of_nonneg_right (add_le_add bnd (le_refl (k 7/2))) (abs_nonneg v)))
  refine c_secant (hk 7) u pos (sub_nonneg.mpr ord) cmp cost ?_ ps
  have z := c_row hk hs hx hp
  dsimp only [vel,Pi.sub_apply] at z
  rw [sg,ite_eq_right (not_lt.mpr (sub_nonneg.mpr ord)),one_mul,abs_of_nonneg (sub_nonneg.mpr ord),
    Cut.total_sub] at z
  apply z.trans
  apply mul_le_mul_of_nonneg_left _ pos
  apply max_le (l.trans (le_add_of_nonneg_left (abs_nonneg _)))
  have e := abs_sub_le (Cut.total x-Cut.total p) v 0
  rw [sub_zero,sub_zero,abs_sub_comm _ v] at e
  linarith only [e,shift]

#print axioms flux_c
end SlowCore
end
end GlobalEnvZ.Crossing.Net
