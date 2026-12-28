import NetSlowCoreAxisSupplyLinear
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



theorem supply_simple (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (fast : k 10+Real.sqrt 2*(k 2*k 4/(k 3+k 4)) ≤ m) :
    Cut.ClassGlobal k m E R := by
  let q := k 2*k 4/(k 3+k 4)
  have d := add_pos (hk 3) (hk 4)
  have p : 0 < q := div_pos (mul_pos (hk 2) (hk 4)) d
  have s : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have a : k 10+q ≤ m := by linarith only [fast,mul_le_mul_of_nonneg_right s p.le]
  have hm := (add_pos (hk 10) p).trans_le a
  have f : supplyRate k m ≤ q := by
    unfold supplyRate q
    apply div_le_div_of_nonneg_left (mul_pos (hk 2) (hk 4)).le d
    linarith only [hk 2,hm]
  have b := (add_le_add le_rfl f).trans a
  apply supply_global hk hm he hr b
  have c : 2*q*(k 10+q) ≤ m*(m+k 10) := by
    have r : Real.sqrt 2*q ≤ m-k 10 := by linarith only [fast]
    have z := mul_self_le_mul_self (by positivity) r
    rw [← sq,mul_pow,Real.sq_sqrt (by norm_num)] at z
    linarith only [z,sq_nonneg (k 10),mul_le_mul_of_nonneg_right a (hk 10).le,mul_pos hm (hk 10)]
  have e : k 2*k 4 ≤ q*(k 3+k 4+m) := by
    unfold q
    rw [div_mul_eq_mul_div,le_div_iff₀ d]
    linarith only [mul_pos (mul_pos (hk 2) (hk 4)) hm]
  have g := (mul_le_mul_of_nonneg_left (add_le_add le_rfl f) (mul_pos (by norm_num : (0:ℝ)<2) p).le).trans c
  have h : 0 < k 10+supplyRate k m := by
    unfold supplyRate
    exact add_pos (hk 10) (div_pos (mul_pos (hk 2) (hk 4)) (add_pos (add_pos d (hk 2)) hm))
  linarith only [mul_le_mul_of_nonneg_right e h.le,mul_le_mul_of_nonneg_right g (add_pos d hm).le]

#print axioms supply_simple

end
end GlobalEnvZ.Crossing.Net.SlowCore
