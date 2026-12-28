import NetSlowCoreAxisTimeUniform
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


open Critical.Copy
variable {ν δ : ℝ}

theorem pair_equations (k : Nine.Rates) (m E R : ℝ) (v : Species) (u : Species) (c : ℝ) :
    let d := u-v
    let V := velocity k m E R u-velocity k m E R v
    let H := c*d 7
    let X := c*(d 0+d 7)
    let T := -(c*d 2)
    let Z := c*mobile d
    c*V 7 = k 8*v 6*(X-H)-(k 9+k 10+m)*H+k 8*u 0*(c*Cut.total d-H) ∧
    c*(V 0+V 7) = k 0*(H-X)+k 1*(T+Z-X)-m*X ∧
    -(c*V 2) = k 2*(X-Z-T)-(k 3+k 4+m)*T := by
  simp [velocity,envz_field,mobile,Cut.total]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem pair_drift (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : 0 ≤ v 6) (s : SensorMargin k v ν d)
    (n : 0 ≤ u 0) (input : k 8*u 0*(c*Cut.total (u-v)) ≤ (k 9+k 10)/16)
    (sm : |c*mobile (u-v)| ≤ ν/4)
    (i : Fin 3) (big : 1/4 < sensorRows ν c (u-v) i)
    (top : ∀ j, sensorRows ν c (u-v) j ≤ sensorRows ν c (u-v) i) :
    sensorRows ν c (velocity k m E R u-velocity k m E R v) i < -d := by
  obtain ⟨a,b,g⟩ := pair_equations k m E R v u c
  simp only [Pi.sub_apply] at a b g
  have p := s.pv
  have t := top 1
  have r := top 0
  have l := top 2
  fin_cases i <;> norm_num [sensorRows] at big t r l ⊢
  · rw [a]
    apply sensor_drop_h hm (add_pos (hk 9) (hk 10)) (mul_nonneg (hk 8).le hp)
      (mul_nonneg (hk 8).le n) s.h s.gain input big
    rw [mul_comm (1+ν)]
    exact (div_le_iff₀ (by positivity)).mp t
  · rw [b]
    exact sensor_drop_x hm (hk 0) (hk 1).le p s.x s.small s.pd big r l (abs_le.mp sm).2
  rw [← neg_lt_neg_iff,g]
  apply sensor_drop_t hm (hk 2) (hk 4) p s.t s.exchange big ?_ (by linarith only [(abs_le.mp sm).1] : -ν/4 ≤ c*mobile (u-v))
  rw [mul_comm (1+ν)]
  exact (div_le_iff₀ (by positivity)).mp t


#print axioms pair_equations
#print axioms pair_drift
end
end GlobalEnvZ.Crossing.Net.SlowCore
