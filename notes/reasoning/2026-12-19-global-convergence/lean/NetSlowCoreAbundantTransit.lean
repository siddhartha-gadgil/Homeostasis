import NetSlowCoreAbundantGraph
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



theorem steady_transit (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R v) (res : R/2 ≤ v 4) :
    v 3+v 5 ≤ 2*transferLag k R*(k 4*v 2) := by
  have b := hk 5
  have i := hk 6
  have j := hk 7
  have n := hp.1
  have pt : 0 < transferLag k R := by unfold transferLag; positivity
  have st : transferTime k R*k 7 ≤ 1 := by
    rw [transferTime,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_pos b hr,i]
  have flow : (k 7+m)*v 5 ≤ k 4*v 2 := by
    have p := hp.2 3
    have q := hp.2 5
    simp [envz_field] at p q
    linarith only [p,q,mul_nonneg hm (n 3).le]
  have f := abundant_filter (m := m) (E := E) hk hr v
  rw [show velocity k m E R v = 0 from funext hp.2,Pi.zero_apply,mul_zero,zero_add] at f
  have t : v 3+v 5+captureError R v ≤ transferLag k R*(k 4*v 2) := by
    rw [← f]
    apply mul_le_mul_of_nonneg_left _ pt.le
    linarith only [flow,mul_le_mul_of_nonneg_right st (mul_nonneg hm (n 5).le)]
  have r : 1/2 ≤ v 4/R := (le_div_iff₀ hr).mpr (by linarith only [res])
  unfold captureError at t
  linarith only [t,mul_le_mul_of_nonneg_right r (n 3).le,n 5]

#print axioms steady_transit
end
end GlobalEnvZ.Crossing.Net.SlowCore
