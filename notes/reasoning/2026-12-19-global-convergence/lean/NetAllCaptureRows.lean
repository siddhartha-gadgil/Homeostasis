import NetAllCapture
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}
def flow (k : Nine.Rates) (m a y r u : ℝ) (z : Species) : Species :=
  ![-(k 0+m+k 8*y)*z 0+(k 1)*z 1+(k 9+k 10)*z 7-(k 8*a)*z 6,
    -(k 1+k 2+m)*z 1+(k 0)*z 0+(k 3)*z 2+(k 7)*z 5,
    -(k 3+k 4+m)*z 2+(k 2)*z 1,
    0,
    0,
    -(k 6+k 7+m)*z 5+(k 5*r)*z 3+(k 5*u)*z 4,
    -(m+k 8*a)*z 6+(k 9)*z 7+(k 7)*z 5-(k 8*y)*z 0,
    -(k 9+k 10+m)*z 7+(k 8*a)*z 6+(k 8*y)*z 0]
def major (k : Nine.Rates) (m a y r u : ℝ) (z : Species) : Species :=
  ![-(k 0+m+k 8*y)*z 0+(k 1)*z 1+(k 9+k 10)*z 7+(k 8*a)*z 6,
    -(k 1+k 2+m)*z 1+(k 0)*z 0+(k 3)*z 2+(k 7)*z 5,
    -(k 3+k 4+m)*z 2+(k 2)*z 1,
    0,
    0,
    -(k 6+k 7+m)*z 5+(k 5*r)*z 3+(k 5*u)*z 4,
    -(m+k 8*a)*z 6+(k 9)*z 7+(k 7)*z 5+(k 8*y)*z 0,
    -(k 9+k 10+m)*z 7+(k 8*a)*z 6+(k 8*y)*z 0]

theorem splitflow (k : Nine.Rates) (m E R : ℝ) (x p : Species) :
    face b g d f l (x-p) (velocity k m E R x-velocity k m E R p) =
    face b g d f l (x-p) (flow k m (x 0) (p 6) (x 4) (p 3) (x-p)) := by
  simp [face,sum,flow,velocity,envz_field]
  ring

set_option maxHeartbeats 1800000 in
theorem majorize {a y r u : ℝ} (hk : ∀ i, 0 < k i)
    (pa : 0 ≤ a) (py : 0 ≤ y) (pr : 0 ≤ r) (pu : 0 ≤ u)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l) (z : Species) :
    face b g d f l z (flow k m a y r u z) ≤
      sum b g d f l (major k m a y r u (fun i => |z i|)) := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have neg (i j : Fin 8) : -(sg (z i)*z j) ≤ |z j| := by simpa using under (z i) (-z j)
  unfold face sum
  gcongr
  · simp [flow,major]
    linarith only [mul_le_mul_of_nonneg_left (under (z 0) (z 1)) (by positivity : 0 ≤ k 1),
      mul_le_mul_of_nonneg_left (under (z 0) (z 7)) (by positivity : 0 ≤ k 9+k 10),
      mul_le_mul_of_nonneg_left (neg 0 6) (by positivity : 0 ≤ k 8*a),congrArg (fun q : ℝ => (k 0+m+k 8*y)*q) (hit (z 0))]
  · simp [flow,major]
    linarith only [mul_le_mul_of_nonneg_left (under (z 1) (z 0)) (by positivity : 0 ≤ k 0),
      mul_le_mul_of_nonneg_left (under (z 1) (z 2)) (by positivity : 0 ≤ k 3),
      mul_le_mul_of_nonneg_left (under (z 1) (z 5)) (by positivity : 0 ≤ k 7),congrArg (fun q : ℝ => (k 1+k 2+m)*q) (hit (z 1))]
  · simp [flow,major]
    linarith only [mul_le_mul_of_nonneg_left (under (z 2) (z 1)) (by positivity : 0 ≤ k 2),congrArg (fun q : ℝ => (k 3+k 4+m)*q) (hit (z 2))]
  · simp [flow,major]
    linarith only [mul_le_mul_of_nonneg_left (under (z 5) (z 3)) (by positivity : 0 ≤ k 5*r),
      mul_le_mul_of_nonneg_left (under (z 5) (z 4)) (by positivity : 0 ≤ k 5*u),congrArg (fun q : ℝ => (k 6+k 7+m)*q) (hit (z 5))]
  · simp [flow,major]
    linarith only [mul_le_mul_of_nonneg_left (under (z 6) (z 7)) (by positivity : 0 ≤ k 9),
      mul_le_mul_of_nonneg_left (under (z 6) (z 5)) (by positivity : 0 ≤ k 7),
      mul_le_mul_of_nonneg_left (neg 6 0) (by positivity : 0 ≤ k 8*y),congrArg (fun q : ℝ => (m+k 8*a)*q) (hit (z 6))]
  · simp [flow,major]
    linarith only [mul_le_mul_of_nonneg_left (under (z 7) (z 6)) (by positivity : 0 ≤ k 8*a),
      mul_le_mul_of_nonneg_left (under (z 7) (z 0)) (by positivity : 0 ≤ k 8*y),congrArg (fun q : ℝ => (k 9+k 10+m)*q) (hit (z 7))]

#print axioms splitflow
#print axioms majorize
end AllCapture
end
end GlobalEnvZ.Crossing.Net
