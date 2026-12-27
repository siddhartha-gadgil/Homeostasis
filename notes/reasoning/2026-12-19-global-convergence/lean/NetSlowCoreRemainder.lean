import NetSlowCorePair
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

def errorCost (A C H K w O : ℝ) :=
  2*A*K + (C+O*A+C*H)*w*K + w*A*(1+O*K+C)

def shiftCost (A H K w : ℝ) := K + H*w*K + w*A

theorem rem_change (hk : ∀ i, 0 < k i)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d)
    (nx : ∀ i, 0 ≤ x i) (np : ∀ i, 0 ≤ p i)
    (sx : Scale k m A C H x) (sp : Scale k m A C H p)
    (l : size (x-p) ≤ K*k 7*distance x p) (hm : 0 ≤ m) :
    |remainder k m b g d x-remainder k m b g d p| ≤
      errorCost A C H K (b+g+d) (k 10)*k 7^2*distance x p := by
  have w := add_pos (add_pos pb pg) pd
  have a : k 8*|x 0| ≤ A*k 7 := by
    rw [abs_of_nonneg (nx 0)]
    apply le_trans _ sx.mass
    apply mul_le_mul_of_nonneg_left _ (hk 8).le
    unfold mobile
    linarith only [nx 1,nx 2,nx 7]
  have y : k 8*|p 7| ≤ A*k 7 := by
    rw [abs_of_nonneg (np 7)]
    apply le_trans _ sp.mass
    apply mul_le_mul_of_nonneg_left _ (hk 8).le
    unfold mobile
    linarith only [np 0,np 1,np 2]
  have lagp : k 8*|lag b g d p| ≤ (b+g+d)*(A*k 7) := by
    linarith only [mul_le_mul_of_nonneg_left sp.mass w.le,
      mul_le_mul_of_nonneg_left (lag_size pb pg pd np) (hk 8).le]
  have e := product_change (hk 8).le a y ((paired x p).2.trans l) ((paired x p).1.trans l)
  have r := product_change (hk 8).le (pooled_cap hk hm nx sx) lagp
    ((lag_change pb pg pd x p).trans (mul_le_mul_of_nonneg_left l w.le)) (pooled_change hk hm sx l)
  unfold remainder errorCost
  rw [show k 8*(x 0*x 7-pooled k m x*lag b g d x)-k 8*(p 0*p 7-pooled k m p*lag b g d p) =
    k 8*(x 0*x 7-p 0*p 7)-k 8*(pooled k m x*lag b g d x-pooled k m p*lag b g d p) by ring]
  apply (abs_sub _ _).trans
  linarith only [e,r]

theorem shift_change (hk : ∀ i, 0 < k i)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d)
    (nx : ∀ i, 0 ≤ x i) (np : ∀ i, 0 ≤ p i)
    (sx : Scale k m A C H x) (sp : Scale k m A C H p)
    (l : size (x-p) ≤ K*k 7*distance x p) (pβ : 0 < β) (one : β ≤ 1) :
    |(corrected k b g d β x-corrected k b g d β p)-(Cut.total x-Cut.total p)| ≤
      shiftCost A H K (b+g+d)*k 7*distance x p := by
  have w := add_pos (add_pos pb pg) pd
  have lagp : k 8*|lag b g d p| ≤ (b+g+d)*(A*k 7) := by
    linarith only [mul_le_mul_of_nonneg_left sp.mass w.le,
      mul_le_mul_of_nonneg_left (lag_size pb pg pd np) (hk 8).le]
  have u : k 8*|Cut.total x| ≤ H := by
    rw [abs_of_nonneg (show 0 ≤ Cut.total x from add_nonneg (nx 6) (nx 7))]
    exact sx.output
  have a : |Cut.total x-Cut.total p| ≤ distance x p := le_add_of_nonneg_right (abs_nonneg _)
  have r := product_change (hk 8).le u lagp
    ((lag_change pb pg pd x p).trans (mul_le_mul_of_nonneg_left l w.le)) a
  rw [show (corrected k b g d β x-corrected k b g d β p)-(Cut.total x-Cut.total p) =
    -β*((x 7-p 7)+k 8*(Cut.total x*lag b g d x-Cut.total p*lag b g d p)) by unfold corrected; ring,
    abs_mul,abs_neg,abs_of_pos pβ]
  apply (mul_le_of_le_one_left (abs_nonneg _) one).trans
  apply (abs_add_le _ _).trans
  unfold shiftCost
  linarith only [((paired x p).2.trans l),r]

#print axioms rem_change
#print axioms shift_change
end SlowCore
end
end GlobalEnvZ.Crossing.Net
