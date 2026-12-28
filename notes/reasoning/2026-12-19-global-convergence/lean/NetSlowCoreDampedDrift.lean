import NetSlowCoreDampedGain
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


def dampControl (k : Nine.Rates) (m s p : ℝ) (w : Species) :=
  loss3 k w+weight3 k*((w 0+p)*(Cut.total w+(w 6)^2/2)+s*m*Cut.total w)

set_option maxHeartbeats 1800000 in
theorem damped_drift (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (nu : ∀ i, 0 ≤ u i)
    (pm : 0 < M) (pd : 0 < d) (sd : d ≤ 1)
    (big : 3*(k 9+k 10) ≤ d^2*k 8*v 0)
    (bd : mag5 (u-v) ≤ M) (fl : k 7*|(u-v) 5| ≤ ε*M)
    (cost : ε+k 9+k 8*v 6 ≤ C*(k 9+k 10))
    (clip : p = min 2 (v 0/M)) (hr : r*(k 9+k 10) = d)
    (hs : 0 ≤ s) (sp : s*k 10 = p)
    (eq : dampLoss k m (s*M) (u-v) =
        (response k (u-v)+weight3 k*(s*M))*(k 7*(u-v) 5)+
        weight3 k*r*(u-v) 6*vel k m E R u v 6) :
    let w := point5 M (u-v)
    dampControl k m s p w ≤ (|response k w|+weight3 k*s)*ε+weight3 k*((2+C)*d) := by
  intro w
  have pw : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  have h7 := hk 7
  have g := damped_gain hk hm hp nu pm pd sd big bd fl cost clip hr
  change (w 0+p)*(w 6)+(w 0+p)*(w 6)^2/2+r*w 6*vel k m E R u v 6/M ≤ (2+C)*d at g
  have row : dampLoss k m s w ≤ (|response k w|+weight3 k*s)*ε+
      weight3 k*(r*w 6*vel k m E R u v 6/M) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos pm)
    rw [add_mul,damp_loss_point pm,eq]
    apply add_le_add
    · apply (le_abs_self _).trans
      rw [abs_mul,abs_mul (k 7),abs_of_pos h7]
      apply (mul_le_mul (abs_add_le _ _) fl (by positivity) (by positivity)).trans
      rw [abs_of_nonneg (mul_nonneg pw.le (mul_nonneg hs pm.le))]
      unfold w
      rw [point_response,abs_div,abs_of_pos pm]
      apply le_of_eq
      field_simp
    · change weight3 k*r*(u-v) 6*vel k m E R u v 6 ≤
        weight3 k*(r*((u-v) 6/M)*vel k m E R u v 6/M)*M^2
      apply le_of_eq
      field_simp
  unfold dampLoss at row
  rw [sp] at row
  unfold dampControl
  unfold Cut.total at row ⊢
  linarith only [row,mul_le_mul_of_nonneg_left g pw.le,mul_nonneg hm (chain_nn hk w)]

#print axioms damped_drift

end
end GlobalEnvZ.Crossing.Net.SlowCore
