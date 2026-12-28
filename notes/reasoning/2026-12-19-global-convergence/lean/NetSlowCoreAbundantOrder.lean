import NetSlowCoreAbundantVelocity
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



variable {K : ℝ}
set_option maxHeartbeats 1400000 in
theorem joint_increase {a' y' a₀ y₀ : ℝ} (pk : 0 < K) (pp : 0 < P)
    (pe : 0 < ε) (se : ε ≤ 1) (na : 0 ≤ a') (ny : 0 ≤ y')
    (ba : |a-a₀| ≤ M) (by' : |y-y₀| ≤ M)
    (da : ε*M < a-a') (dy : ε*M < y-y')
    (gap : K*(a*y-a'*y') ≤ 10*(P*M)) :
    ε^2*(K*(a₀+y₀)) ≤ 40*P := by
  have mn := (abs_nonneg _).trans ba
  have pa := na.trans (sub_nonneg.mp ((mul_nonneg pe.le mn).trans da.le))
  have py := ny.trans (sub_nonneg.mp ((mul_nonneg pe.le mn).trans dy.le))
  have pm : 0 < M := by
    rcases mn.eq_or_lt with e|h
    · rw [← e,mul_zero] at da dy
      have h : a'*y' < a*y := by
        apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_pos.mp da).le ny)
        exact mul_lt_mul_of_pos_left (sub_pos.mp dy) (na.trans_lt (sub_pos.mp da))
      linarith only [gap,e,mul_pos pk (sub_pos.mpr h),congrArg (fun x => P*x) e]
    exact h
  have la : ε*(K*a) ≤ 10*P := by
    apply le_of_mul_le_mul_right _ pm
    apply le_trans _ (by linarith only [gap] : K*(a*y-a'*y') ≤ 10*P*M)
    have g : ε*M*a ≤ a*y-a'*y' := by
      linarith only [mul_le_mul_of_nonneg_left dy.le pa,
        mul_le_mul_of_nonneg_right (sub_nonneg.mp ((mul_nonneg pe.le mn).trans da.le)) ny]
    linarith only [mul_le_mul_of_nonneg_left g pk.le]
  have ly : ε*(K*y) ≤ 10*P := by
    apply le_of_mul_le_mul_right _ pm
    have g : ε*M*y ≤ a*y-a'*y' := by
      linarith only [mul_le_mul_of_nonneg_left da.le py,
        mul_le_mul_of_nonneg_left (sub_nonneg.mp ((mul_nonneg pe.le mn).trans dy.le)) na]
    linarith only [gap,mul_le_mul_of_nonneg_left g pk.le]
  have lm : ε^2*K*M ≤ 10*P := by
    linarith only [la,mul_le_mul_of_nonneg_left (show ε*M ≤ a by linarith only [na,da])
      (mul_pos pe pk).le]
  have b : a₀+y₀ ≤ a+y+2*M := by linarith only [(abs_le.mp ba).1,(abs_le.mp by').1]
  linarith only [lm,mul_le_mul_of_nonneg_left b (mul_pos (sq_pos_of_pos pe) pk).le,
    mul_le_mul_of_nonneg_left la pe.le,mul_le_mul_of_nonneg_left ly pe.le,
    mul_le_mul_of_nonneg_right se pp.le]

#print axioms joint_increase
end
end GlobalEnvZ.Crossing.Net.SlowCore
