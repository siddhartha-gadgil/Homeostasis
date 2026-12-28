import NetSlowCoreAdjustSupply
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


def reserveRate (k : Nine.Rates) (m : ℝ) :=
  m+supplyCost k m*(k 0+m)/k 1

theorem reserve_balance (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) :
    inflow k m E v = reserveRate k m*v 0+(m+supplyCost k m*m/k 1)*v 7 := by
  have a := hp.2 0
  have z := hp.2 1
  have t := hp.2 2
  have h := hp.2 7
  simp [envz_field] at a z t h
  have pos := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have eq : supplyCost k m*v 1 = m*v 1+(k 4+m)*v 2 := by
    unfold supplyCost
    rw [add_mul,div_mul_eq_mul_div,add_right_inj,div_eq_iff pos.ne']
    linear_combination (k 4+m)*t
  have lo : inflow k m E v = m*v 0+m*v 7+supplyCost k m*v 1 := by
    unfold inflow
    rw [eq]
    linarith only [a,z,t,h]
  rw [lo]
  unfold reserveRate
  have hb := hk 1
  field_simp
  linear_combination supplyCost k m*(a+h)

theorem reserve_bound (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v)
    (slow : m+2*(supplyCost k m*m/k 1) ≤ k 10) :
    inflow k m E v ≤ 2*reserveRate k m*v 0 := by
  have a := hp.2 6
  have h := hp.2 7
  simp [envz_field] at a h
  have l : (m+k 10)*v 7 ≤ inflow k m E v := by
    unfold inflow
    linarith only [a,h,mul_nonneg hm he.le,mul_nonneg hm (hp.1 6).le]
  linarith only [l,mul_le_mul_of_nonneg_right slow (hp.1 7).le,reserve_balance hk hm hp]

#print axioms reserve_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
