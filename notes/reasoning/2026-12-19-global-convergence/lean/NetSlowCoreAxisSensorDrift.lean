import NetSlowCoreAxisSensorDrop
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

structure SensorMargin (k : Nine.Rates) (v : Species) (ν d : ℝ) : Prop where
  pv : 0 < ν
  small : ν ≤ 1
  pd : 0 < d
  h : 16*d ≤ k 9+k 10
  x : 16*d ≤ k 0*ν
  t : 16*d ≤ k 4
  gain : k 8*v 6*ν ≤ (k 9+k 10)/2
  exchange : 2*ν*k 2 ≤ k 3

theorem sensor_drift (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (s : SensorMargin k v ν d)
    (n : 0 ≤ u 0) (input : k 8*u 0*(c*Cut.total (u-v)) ≤ (k 9+k 10)/16)
    (sm : |c*mobile (u-v)| ≤ ν/4)
    (i : Fin 3) (big : 1/4 < sensorRows ν c (u-v) i)
    (top : ∀ j, sensorRows ν c (u-v) j ≤ sensorRows ν c (u-v) i) :
    sensorRows ν c (velocity k m E R u) i < -d := by
  obtain ⟨a,b,g⟩ := sensor_equations hp u c
  have p := s.pv
  have t := top 1
  have r := top 0
  have l := top 2
  fin_cases i <;> norm_num [sensorRows] at big t r l ⊢
  · rw [a]
    apply sensor_drop_h hm (add_pos (hk 9) (hk 10)) (mul_pos (hk 8) (hp.1 6)).le
      (mul_nonneg (hk 8).le n) s.h s.gain input big
    rw [mul_comm (1+ν)]
    exact (div_le_iff₀ (by positivity)).mp t
  · rw [b]
    exact sensor_drop_x hm (hk 0) (hk 1).le p s.x s.small s.pd big r l (abs_le.mp sm).2
  rw [← neg_lt_neg_iff,g]
  apply sensor_drop_t hm (hk 2) (hk 4) p s.t s.exchange big ?_ (by linarith only [(abs_le.mp sm).1] : -ν/4 ≤ c*mobile (u-v))
  rw [mul_comm (1+ν)]
  exact (div_le_iff₀ (by positivity)).mp t

#print axioms sensor_drift
end
end GlobalEnvZ.Crossing.Net.SlowCore
