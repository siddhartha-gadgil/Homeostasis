import NetSlowCoreDampedProduct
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


set_option maxHeartbeats 1200000 in
theorem damped_row (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (pa : 0 < v 0) (nn : 0 ≤ u 0)
    (pm : 0 < M) (pd : 0 < d)
    (large : 3*(k 9+k 10) ≤ d^2*k 8*v 0)
    (a : (u-v) 0 = M*s) (out : (u-v) 6 = M*Y)
    (bound : |s| ≤ 1) (hp : p = min 2 (v 0/M)) :
    (k 9+k 10)*((s+p)*Y)*M+d*Y*vel k m E R u v 6 ≤
      3*(k 9+k 10)*d*M/2 + d*Y*(k 7*(u-v) 5+k 9*(u-v) 7-k 8*v 6*(u-v) 0)
      -d*k 8*u 0*Y^2*M/2 := by
  have eq : v 0+M*s = u 0 := by
    rw [← a,Pi.sub_apply]
    ring
  obtain ⟨lo,hi,cmp⟩ := clipped_sensor pm pa (abs_le.mp bound).1 (abs_le.mp bound).2
    (nn.trans eq.ge) hp
  rw [eq] at cmp
  have h := damped_product pd lo hi cmp large (add_pos (hk 9) (hk 10)) (hk 8) Y
  have e : vel k m E R u v 6 = k 7*(u-v) 5+k 9*(u-v) 7-k 8*v 6*(u-v) 0
      -(k 8*u 0+m)*(M*Y) := by
    rw [← out]
    simp [vel,velocity,envz_field]
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right h pm.le,
    mul_nonneg (mul_nonneg (mul_nonneg pd.le hm) (sq_nonneg Y)) pm.le]

#print axioms damped_row

end
end GlobalEnvZ.Crossing.Net.SlowCore
