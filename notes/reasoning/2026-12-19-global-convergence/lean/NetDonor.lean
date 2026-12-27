import NetReserve
import NetPivots
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

def donorLoss (a : Prices k p) (m : ℝ) (b : Weights) (r y X Y U D H : ℝ) :=
  (a.last m+a.h*k 8*y)*H^2+b.x*(k 0+k 1+m)*X^2+
  (k 7+a.c*(k 6+m+k 5*r))*D^2+(b.u*(k 4+k 7+m)-(k 7)^2/(2*m))*U^2+
  b.y*(k 2+k 3+m)*Y^2-(b.x*k 0+a.h*k 8*y)*X*H-(b.x*k 1+b.y*k 2)*X*Y-
  (b.y*k 7+a.c*k 4)*Y*D-(b.u*k 7+k 7+a.c*(k 6-k 4))*U*D-
  (b.y*(k 3-k 7)+b.u*k 4)*U*Y

def DonorCheck (a : Prices k p) (m : ℝ) (b : Weights) (r y : ℝ) :=
  Pivots (a.last m+a.h*k 8*y) (b.x*(k 0+k 1+m)) (k 7+a.c*(k 6+m+k 5*r))
    (b.u*(k 4+k 7+m)-(k 7)^2/(2*m)) (b.y*(k 2+k 3+m)) (b.x*k 0+a.h*k 8*y)
    (b.x*k 1+b.y*k 2) (b.y*k 7+a.c*k 4) (b.u*k 7+k 7+a.c*(k 6-k 4))
    (b.y*(k 3-k 7)+b.u*k 4)

def DonorVertex (a : Prices k p) (m : ℝ) (b : Weights) (r y : ℝ) :=
  ∀ X Y U D H, 0 ≤ donorLoss a m b r y X Y U D H

theorem donor_vertex {a : Prices k p} {b : Weights} {r y : ℝ} (h : DonorCheck a m b r y) :
    DonorVertex a m b r y := five h

theorem donor_nonneg (hk : ∀ i, 0 < k i) {a : Prices k p} {b : Weights}
    {r y B : ℝ} (pb : 0 < B) (nr : R-B ≤ r) (ny : 0 ≤ y) (ly : y ≤ B)
    (low : DonorVertex a m b (R-B) 0) (high : DonorVertex a m b (R-B) B)
    (X Y U D H : ℝ) : 0 ≤ donorLoss a m b r y X Y U D H := by
  let f := fun r y => donorLoss a m b r y X Y U D H
  have l : 0 ≤ f (R-B) 0 := low X Y U D H
  have h : 0 ≤ f (R-B) B := high X Y U D H
  change 0 ≤ f r y
  apply nonneg_of_mul_nonneg_right _ pb
  rw [show B*f r y = (B-y)*f (R-B) 0+y*f (R-B) B+
    B*(a.c*k 5)*(r-(R-B))*D^2 by unfold f donorLoss; ring]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ly) l) (mul_nonneg ny h))
    (mul_nonneg (mul_nonneg (mul_pos pb (mul_pos a.cp (hk 5))).le (sub_nonneg.mpr nr))
      (sq_nonneg _))

#print axioms donor_nonneg
end
end GlobalEnvZ.Crossing.Net
