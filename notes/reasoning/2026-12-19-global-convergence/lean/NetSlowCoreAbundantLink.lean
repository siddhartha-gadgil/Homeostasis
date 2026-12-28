import NetSlowCoreAbundantReserveADP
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



theorem adp_link (u : AbundantPath P) (pc : 0 < C) (res : u.sensor ≤ C*u.ref 0)
    (t : ℝ) (y : u.path t 6 ≤ B*u.sensor) :
    |u.deviation t 6| ≤ C*(5*P/(u.rates 8*u.sensor)+B*|u.deviation t 0|) := by
  let z := u.path t
  let v := u.ref
  let k := u.rates
  have pk : 0 < k 8 := u.positive 8
  have p := mul_pos pk u.he
  have m := u.pos
  have nz : 0 ≤ z 6 := u.invariant.nonneg z (u.mem t) 6
  have nv : 0 < v 0 := u.steady.1 0
  have gap : |k 8*(z 0*z 6-v 0*v 6)| ≤ 5*(P*u.scale) :=
    drift_product u.positive u.hm u.drift u.invariant u.steady u.bound (u.mem t)
  have a : k 8*v 0*|z 6-v 6| ≤ 5*(P*u.scale)+k 8*|z 0-v 0| *(B*u.sensor) := by
    have h := abs_sub (k 8*(z 0*z 6-v 0*v 6)) (k 8*(z 0-v 0)*z 6)
    rw [show k 8*(z 0*z 6-v 0*v 6)-k 8*(z 0-v 0)*z 6 = k 8*v 0*(z 6-v 6) by ring,
      abs_mul,abs_of_pos (mul_pos pk nv),abs_mul (k 8*(z 0-v 0)),abs_of_nonneg nz,
      abs_mul (k 8) (z 0-v 0),abs_of_pos pk] at h
    exact h.trans (add_le_add gap (mul_le_mul_of_nonneg_left y (mul_nonneg pk.le (abs_nonneg _))))
  change |(z 6-v 6)/u.scale| ≤ C*(5*P/(k 8*u.sensor)+B*|(z 0-v 0)/u.scale|)
  rw [abs_div,abs_div,abs_of_pos m]
  change u.sensor ≤ C*v 0 at res
  have he := u.he
  field_simp
  linarith only [mul_le_mul_of_nonneg_left a pc.le,
    mul_le_mul_of_nonneg_right res (mul_nonneg pk.le (abs_nonneg (z 6-v 6)))]

#print axioms adp_link
end
end GlobalEnvZ.Crossing.Net.SlowCore
