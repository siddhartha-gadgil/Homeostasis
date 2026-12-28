import NetSlowCoreAxisRelayUniform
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



def relayLimit (P : ℝ) :=
  (axisCeiling P+P*axisCost P)*(axisCeiling P+P+P*(1+P*delayLimit P))

set_option maxHeartbeats 2000000 in
theorem relay_failure (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P) (bad : ¬ Cut.ClassGlobal k m E R) :
    m^2*(k 9+k 10) ≤ k 8*E*relayLimit P := by
  have p := zero_lt_one.trans_le w.unit
  have ac : 0 < axisCost P := lt_of_lt_of_le (by norm_num) (axis_cost w.unit)
  have pc : 0 < axisCeiling P := by unfold axisCeiling; positivity
  have d := window_delays hk w
  have pd := p.trans_le d.1
  have m0 : m ≤ axisCeiling P := le_of_not_gt fun h =>
    bad (pool_global hk he hr hm ((axis_ceiling hk hm w o).trans_lt h))
  have a : 0 < delayA k := one_div_pos.mpr (hk 0)
  have z : 0 < delayZ k := by
    unfold delayZ
    have := hk 1
    have := hk 2
    positivity
  have t : 0 < delayT k := by
    unfold delayT
    have := hk 3
    have := hk 4
    positivity
  have u : delayZ k+delayT k ≤ delayLimit P := by linarith only [a,d.2.1]
  have c : relayCost k ≤ 1+P*delayLimit P :=
    add_le_add le_rfl (mul_le_mul o u (add_pos z t).le p.le)
  have l : 0 < relayCost k := add_pos zero_lt_one (mul_pos (hk 10) (add_pos z t))
  have x := add_le_add m0 (mul_le_mul_of_nonneg_right w.f ac.le)
  have y := add_le_add (add_le_add m0 o) (mul_le_mul w.f c l.le p.le)
  unfold relayLimit
  have n := mul_pos (hk 8) he
  rcases hm.eq_or_lt with e|g
  · rw [← e]
    norm_num
    positivity
  have h := le_of_not_gt fun h => bad (relay_uniform hk g he hr w o h)
  apply le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hm) (sq_nonneg m))
  apply h.trans
  rw [mul_assoc (k 8*E)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul x y
    (add_nonneg (add_nonneg hm (hk 10).le) (mul_pos (hk 4) l).le) (by positivity)) n.le

#print axioms relay_failure

end
end GlobalEnvZ.Crossing.Net.SlowCore
