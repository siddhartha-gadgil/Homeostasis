import NetSlowCoreAxisBarrier
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}
variable {ι : ℝ}
variable {ν : ℝ}

def sensorRows (ν c : ℝ) (z : Species) : Fin 3 → ℝ :=
  ![c*z 7,c*(z 0+z 7)/(1+ν),-(c*z 2)]

theorem sensor_path {X : ℝ → Species} {Y : Species} (ν c : ℝ)
    (dx : HasDerivAt X Y 0) (i : Fin 3) :
    HasDerivAt (fun t => sensorRows ν c (X t) i) (sensorRows ν c Y i) 0 := by
  have h := hasDerivAt_pi.mp dx
  fin_cases i <;> norm_num [sensorRows]
  · exact (h 7).const_mul c
  · exact (((h 0).add (h 7)).const_mul c).div_const _
  exact ((h 2).const_mul c).neg

set_option maxHeartbeats 1800000 in
theorem sensor_equations (hp : Growth.PositiveSteady k m E R v) (u : Species) (c : ℝ) :
    let d := u-v
    let V := velocity k m E R u
    let H := c*d 7
    let X := c*(d 0+d 7)
    let T := -(c*d 2)
    let Z := c*mobile d
    c*V 7 = k 8*v 6*(X-H)-(k 9+k 10+m)*H+k 8*u 0*(c*Cut.total d-H) ∧
    c*(V 0+V 7) = k 0*(H-X)+k 1*(T+Z-X)-m*X ∧
    -(c*V 2) = k 2*(X-Z-T)-(k 3+k 4+m)*T := by
  have e := hp.2 7
  have f := hp.2 0
  have g := hp.2 2
  simp [envz_field] at e f g
  simp [velocity,envz_field,mobile,Cut.total]
  refine ⟨?_,?_,?_⟩
  · linear_combination c*e
  · linear_combination c*e+c*f
  linear_combination -c*g

#print axioms sensor_path
#print axioms sensor_equations
end
end GlobalEnvZ.Crossing.Net.SlowCore
