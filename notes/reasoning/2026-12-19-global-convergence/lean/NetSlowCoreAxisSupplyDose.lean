import NetSlowCoreAxisSupplyGlobal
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



set_option maxHeartbeats 2000000 in
theorem supply_dose (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (small : k 8*(E+2*(k 1/k 0)*min R (k 4*E/m))*(k 10+supplyRate k m) ≤
      m*(k 9+k 10+m)) : Cut.ClassGlobal k m E R := by
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm.le (fun e => (hm.ne' e).elim)
  have n := hp.1
  have r : v 4+v 5+v 6+v 7 = R := congrFun tp 1
  have b : v 6 ≤ min R (k 4*E/m) := by
    apply le_min
    · linarith only [r,n 4,n 5,n 7]
    rw [le_div_iff₀ hm,mul_comm]
    exact relay_supply hk hm hp tp
  have A := hk 0
  have B := hk 1
  have K := hk 8
  have Q : 0 < k 10+supplyRate k m := by
    have := hk 10
    have := hk 2
    have := hk 3
    have := hk 4
    unfold supplyRate
    positivity
  let s := (k 10+supplyRate k m)/m
  have sp : 0 < s := div_pos Q hm
  have rate : m*s = k 10+supplyRate k m := mul_div_cancel₀ _ hm.ne'
  have c : k 8*(E+2*(k 1/k 0)*v 6)*s ≤ k 9+k 10+m := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_left_comm,rate]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(k 1/k 0)))) K.le) Q.le).trans small
  apply supply_test hk hm he hr hp tp rate
  have x : max (s-1) 0 ≤ s := max_le (by linarith) sp.le
  have h : k 1 ≤ (k 0+m)*(k 1/k 0) := by
    calc
      _ = k 0*(k 1/k 0) := (mul_div_cancel₀ _ A.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hm.le) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left c (add_pos A hm).le,
    mul_le_mul_of_nonneg_left x (mul_pos (add_pos A hm) (mul_pos K he)).le,
    mul_le_mul_of_nonneg_right h (mul_pos sp (mul_pos K (n 6))).le,
    mul_pos hm (mul_pos K (n 6))]

#print axioms supply_dose

end
end GlobalEnvZ.Crossing.Net.SlowCore
