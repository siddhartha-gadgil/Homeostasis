import NetDonor
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
local notation "Obs" => C(pool E R,ℝ)

theorem donor_row (hm : 0 < m) (hp : Growth.PositiveSteady k m E R p)
    (a : Prices k p) (b : Weights) (hx : x ∈ pool E R) :
    let z := x-p
    let v := velocity k m E R x
    V z*V v+a.c*((U z+z 5)*(U v+v 5))+a.h*(z 7*v 7)+m/2*(V z*V z)+
      b.x*(X z*X v)+b.y*(Y z*Y v)+b.u*(U z*U v) +
      donorLoss a m b (x 4) (x 6) (X z) (Y z) (U z) (U z+z 5) (z 7) ≤ 0 := by
  intro z v
  have row : Chain k m 0 z v := by simpa using shift k m E R 1 0 x p hp
  have h := chemical hm hp a hx
  have c := transfer_row hm hp hx
  change v 5 = k 5*x 4*(-U z-z 5)-k 5*p 3*(V z+z 5)-(k 6+k 7+m)*z 5 at c
  change V z*V v+a.c*(z 5*v 5)+a.h*(z 7*v 7) +
    (m*(V z*V z)+a.first m*(z 5*z 5)+a.last m*(z 7*z 7)) =
    a.c*k 5*(x 4*z 5*(-U z-z 5))+a.h*k 8*(x 6*z 7*(X z-z 7)) at h
  have sqr : 0 ≤ m/2*(V z)^2+k 7*V z*U z+(k 7)^2/(2*m)*(U z)^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*m by positivity)
    convert sq_nonneg (m*V z+k 7*U z) using 1
    field_simp
    ring
  rw [row.first,row.middle,row.last,c]
  rw [c] at h
  unfold donorLoss
  unfold Prices.first at h
  linear_combination h - (U z*(V z+z 5))*a.bind + sqr

#print axioms donor_row
end
end GlobalEnvZ.Crossing.Net
