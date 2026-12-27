import NetStill
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

structure Weights where
  x : ℝ
  y : ℝ
  u : ℝ

def loss (a : Prices k p) (m : ℝ) (b : Weights) (r y X Y U C H : ℝ) :=
  a.first m*C^2+a.last m*H^2 -
    a.c*k 5*(r*C*(-U-C))-a.h*k 8*(y*H*(X-H)) -
    b.x*X*(k 1*(Y-X)+k 0*(H-X)-m*X) -
    b.y*Y*(k 2*(X-Y)+k 3*(U-Y)+k 7*C-m*Y) -
    b.u*U*(k 4*(Y-U)+k 7*C-m*U)

def Vertex (a : Prices k p) (m : ℝ) (b : Weights) (r y : ℝ) :=
  ∀ X Y U C H : ℝ, 0 ≤ loss a m b r y X Y U C H

theorem triangle (a : Prices k p) (b : Weights) (hr : 0 < R)
    (empty : Vertex a m b 0 0) (left : Vertex a m b R 0) (right : Vertex a m b 0 R)
    {r y : ℝ} (nr : 0 ≤ r) (ny : 0 ≤ y) (l : r+y ≤ R) : Vertex a m b r y := by
  intro X Y U C H
  apply nonneg_of_mul_nonneg_right _ hr
  have eq : loss a m b r y X Y U C H * R =
      (R-(r+y))*loss a m b 0 0 X Y U C H +
      r*loss a m b R 0 X Y U C H + y*loss a m b 0 R X Y U C H := by
    unfold loss
    ring
  rw [mul_comm R,eq]
  exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr l) (empty ..))
    (mul_nonneg nr (left ..))) (mul_nonneg ny (right ..))

#print axioms triangle
end
end GlobalEnvZ.Crossing.Net
