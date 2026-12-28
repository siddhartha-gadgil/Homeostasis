import NetSlowCoreAdjustPool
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


set_option maxHeartbeats 1400000 in
theorem uniform_pool_cost (hk : ∀ i, 0 < k i) (lt : 1 ≤ T) (ll : 1 ≤ L)
    (up : delayA k+delayZ k+delayT k ≤ T)
    (bt : 1 ≤ delayT k*T) (ot : 1 ≤ k 10*T) :
    poolCost k L ≤ 16*L*T^5 := by
  obtain ⟨pd,pg,pb⟩ := delay_pos hk
  have pt := zero_lt_one.trans_le lt
  have pl := zero_lt_one.trans_le ll
  have pf : 0 < outputWeight k L := div_pos pb (by positivity)
  have pc := lt_min zero_lt_one (mul_pos (hk 10) pf)
  have small : outputWeight k L ≤ delayT k := by
    unfold outputWeight
    rw [div_le_iff₀ (by positivity : 0 < 2*L)]
    linarith only [mul_le_mul_of_nonneg_left ll pb.le,pb]
  have f : 2*L*outputWeight k L = delayT k := mul_div_cancel₀ _ (by positivity)
  have den : 1 ≤ 2*L*T^2*min 1 (k 10*outputWeight k L) := by
    rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 2*L*T^2)]
    apply le_min
    · have t : 1 ≤ T^2 := one_le_pow₀ lt
      linarith only [one_le_mul_of_one_le_of_one_le ll t]
    · have a := one_le_mul_of_one_le_of_one_le bt ot
      rw [← f] at a
      linarith only [a]
  have d := one_le_mul_of_one_le_of_one_le den bt
  have a : delayT k+delayZ k+delayA k+outputWeight k L ≤ 2*T := by
    linarith only [small,up,pd,pg]
  have b : delayT k+delayZ k+outputWeight k L ≤ 2*T := by linarith only [a,pd]
  unfold poolCost loadCost
  rw [div_le_iff₀ (mul_pos pc pb)]
  linarith only [mul_le_mul a b (by positivity) (by positivity),
    mul_le_mul_of_nonneg_left d (sq_nonneg T)]

def rateLimit (P : ℝ) := 1+2*(1+(P+1)*P)*P

theorem uniform_reserve (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (sm : m ≤ 1)
    (pa : k 0 ≤ P*k 1) (pb : 1 ≤ P*k 1) (pc : k 2 ≤ P*k 3) (pf : k 4 ≤ P) :
    reserveRate k m ≤ rateLimit P ∧ m+2*(supplyCost k m*m/k 1) ≤ m*rateLimit P := by
  have pp := (hk 4).trans_le pf
  have d := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have cost : supplyCost k m ≤ 1+(P+1)*P := by
    unfold supplyCost
    apply add_le_add sm
    rw [div_le_iff₀ d]
    have c : k 2 ≤ P*(k 3+k 4+m) := pc.trans
      (mul_le_mul_of_nonneg_left (by linarith only [hk 4,hm]) pp.le)
    linarith only [mul_le_mul (add_le_add pf sm) c (hk 2).le (by positivity)]
  have pos := supply_cost_pos hk hm
  have a : k 0+m ≤ 2*P*k 1 := by linarith only [pa,sm,pb]
  have h1 := hk 1
  unfold reserveRate rateLimit
  constructor
  · apply add_le_add sm
    rw [div_le_iff₀ h1]
    linarith only [mul_le_mul cost a (add_nonneg (hk 0).le hm) (by positivity)]
  have b := mul_le_mul_of_nonneg_left pb pos.le
  have g : supplyCost k m*m/k 1 ≤ m*((1+(P+1)*P)*P) := by
    rw [div_le_iff₀ h1]
    linarith only [mul_le_mul_of_nonneg_right b hm,
      mul_le_mul_of_nonneg_right cost (mul_nonneg (mul_pos pp h1).le hm)]
  linarith only [g]

#print axioms uniform_pool_cost
#print axioms uniform_reserve

end
end GlobalEnvZ.Crossing.Net.SlowCore
