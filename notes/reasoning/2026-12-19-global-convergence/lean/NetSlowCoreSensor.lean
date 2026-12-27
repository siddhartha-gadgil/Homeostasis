import NetSlowCoreComplex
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

set_option maxHeartbeats 2400000 in
theorem sensor (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hx : x ∈ S) (hp : p ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*H*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hy : p 6 ≤ H) :
    let z := x-p
    support b g d f z (vel k m E R x p)+m*width b g d f z ≤
      -size z+(b+g)*k 7*|z 5|+(2*(b+g+d)+f)*k 8*x 0*|Cut.total z| := by
  intro z
  let v := vel k m E R x p
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pa : 0 ≤ x 0 := hs.nonneg x hx 0
  have py : 0 ≤ p 6 := hs.nonneg p hp 6
  have a0 : sg (z 0)*v 0 ≤ -(k 0+m+k 8*p 6)*|z 0|+(k 1)*|(z 1)|+(k 9+k 10+k 8*x 0)*|(z 7)|+(k 8*x 0)*|(Cut.total z)| := by
    have eq : v 0 = -(k 0+m+k 8*p 6)*z 0+(k 1)*(z 1)+(k 9+k 10+k 8*x 0)*(z 7)-(k 8*x 0)*(Cut.total z) := by
      simp [v,vel,velocity,envz_field,z,Cut.total]
      ring
    rw [eq]
    linarith only [congrArg (fun u => (k 0+m+k 8*p 6)*u) (AllCapture.hit (z 0)),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 0) (z 1)) (by positivity : 0 ≤ k 1),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 0) (z 7)) (by positivity : 0 ≤ k 9+k 10+k 8*x 0),
      mul_le_mul_of_nonneg_left (show -(sg (z 0)*(Cut.total z)) ≤ |(Cut.total z)| by simpa using AllCapture.under (z 0) (-(Cut.total z))) (by positivity : 0 ≤ k 8*x 0)]
  have a1 : sg (z 1)*v 1 ≤ -(k 1+k 2+m)*|z 1|+(k 0)*|(z 0)|+(k 3)*|(z 2)|+(k 7)*|(z 5)| := by
    have eq : v 1 = -(k 1+k 2+m)*z 1+(k 0)*(z 0)+(k 3)*(z 2)+(k 7)*(z 5) := by
      simp [v,vel,velocity,envz_field,z]
      ring
    rw [eq]
    linarith only [congrArg (fun u => (k 1+k 2+m)*u) (AllCapture.hit (z 1)),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 1) (z 0)) (by positivity : 0 ≤ k 0),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 1) (z 2)) (by positivity : 0 ≤ k 3),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 1) (z 5)) (by positivity : 0 ≤ k 7)]
  have a2 : sg (z 2)*v 2 ≤ -(k 3+k 4+m)*|z 2|+(k 2)*|(z 1)| := by
    have eq : v 2 = -(k 3+k 4+m)*z 2+(k 2)*(z 1) := by
      simp [v,vel,velocity,envz_field,z]
      ring
    rw [eq]
    linarith only [congrArg (fun u => (k 3+k 4+m)*u) (AllCapture.hit (z 2)),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 2) (z 1)) (by positivity : 0 ≤ k 2)]
  have a7 : sg (z 7)*v 7 ≤ -(k 9+k 10+m+k 8*x 0)*|z 7|+(k 8*x 0)*|(Cut.total z)|+(k 8*p 6)*|(z 0)| := by
    have eq : v 7 = -(k 9+k 10+m+k 8*x 0)*z 7+(k 8*x 0)*(Cut.total z)+(k 8*p 6)*(z 0) := by
      simp [v,vel,velocity,envz_field,z,Cut.total]
      ring
    rw [eq]
    linarith only [congrArg (fun u => (k 9+k 10+m+k 8*x 0)*u) (AllCapture.hit (z 7)),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 7) (Cut.total z)) (by positivity : 0 ≤ k 8*x 0),
      mul_le_mul_of_nonneg_left (AllCapture.under (z 7) (z 0)) (by positivity : 0 ≤ k 8*p 6)]
  change support b g d f z v + _ ≤ _
  unfold support width read size
  linarith only [mul_le_mul_of_nonneg_left a0 (add_pos (add_pos pb pg) pd).le,
    mul_le_mul_of_nonneg_left a1 (add_pos pb pg).le,mul_le_mul_of_nonneg_left a2 pb.le,
    mul_le_mul_of_nonneg_left a7 (add_pos (add_pos (add_pos pb pg) pd) pf).le,
    congrArg (fun u => u*|z 0|) hd,congrArg (fun u => u*|z 1|) hg,
    congrArg (fun u => u*|z 2|) hb,congrArg (fun u => u*|z 7|) hf,
    mul_nonneg (mul_nonneg (mul_pos h8 pf).le pa) (abs_nonneg (z 7)),
    mul_le_mul_of_nonneg_left hy (mul_nonneg (mul_pos h8 pf).le (abs_nonneg (z 0)))]

#print axioms sensor
end SlowCore
end
end GlobalEnvZ.Crossing.Net
