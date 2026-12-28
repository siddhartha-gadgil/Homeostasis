import NetSlowCoreAxisRelayFree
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



theorem relay_uniform (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (small : k 8*E*(m+k 4*axisCost P)*(m+k 10+k 4*relayCost k) <
      m^2*(k 9+k 10+m)) : Cut.ClassGlobal k m E R := by
  have hy : m = 0 → Growth.Y k < R := fun e => (hm.ne' e).elim
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm.le hy
  have c : 0 < relayCost k := by
    have := hk 0
    have := hk 1
    have := hk 2
    have := hk 3
    have := hk 4
    have := hk 10
    unfold relayCost delayT delayZ delayA
    positivity
  have b := add_pos (hk 10) (mul_pos (hk 4) c)
  let a := m/(m+(k 10+k 4*relayCost k))
  have d := add_pos hm b
  have pa := div_pos hm d
  have ha : a < 1 := (div_lt_one d).mpr (lt_add_of_pos_right _ b)
  have f : (k 10+k 4*relayCost k)*a < m := by
    unfold a
    rw [← mul_div_assoc,div_lt_iff₀ d]
    linarith only [sq_pos_of_pos hm]
  have h := mul_pos (hk 4) c
  have out : k 10*a < m := by linarith only [f,mul_pos h pa]
  have feed : k 4*relayCost k*a ≤ m := by linarith only [f,mul_pos (hk 10) pa]
  refine relay_free hk hm he hr hp tp w o ?_ ha out feed
  unfold a
  rw [div_mul_eq_mul_div,le_div_iff₀ d]
  apply le_of_mul_le_mul_left _ hm
  have ac : 0 < axisCost P := lt_of_lt_of_le (by norm_num) (axis_cost w.unit)
  linarith only [small,mul_le_mul_of_nonneg_right (relay_supply hk hm hp tp)
    (mul_pos (mul_pos (hk 8) ac) d).le]

#print axioms relay_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore
