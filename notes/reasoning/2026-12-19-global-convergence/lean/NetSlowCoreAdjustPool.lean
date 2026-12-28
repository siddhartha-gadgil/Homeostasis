import NetSlowCoreAdjustReserve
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


def delayA (k : Nine.Rates) := 1/k 0
def delayZ (k : Nine.Rates) := (1+k 1*delayA k)/k 2
def delayT (k : Nine.Rates) := (1+k 3*delayZ k)/k 4
def outputWeight (k : Nine.Rates) (L : ℝ) := delayT k/(2*L)
def poolCost (k : Nine.Rates) (L : ℝ) :=
  loadCost (delayT k) (delayZ k) (delayA k) (outputWeight k L)
    (min 1 (k 10*outputWeight k L))

theorem delay_pos (hk : ∀ i, 0 < k i) :
    0 < delayA k ∧ 0 < delayZ k ∧ 0 < delayT k := by
  have a := hk 0
  have b := hk 1
  have c := hk 2
  have d := hk 3
  have e := hk 4
  unfold delayT delayZ delayA
  exact ⟨by positivity,by positivity,by positivity⟩

theorem pool_cost_pos (hk : ∀ i, 0 < k i) (pl : 0 < L) : 0 < poolCost k L := by
  obtain ⟨a,z,t⟩ := delay_pos hk
  have o := hk 10
  unfold poolCost loadCost outputWeight
  positivity

set_option maxHeartbeats 1000000 in
theorem positive_pool (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hp : Growth.PositiveSteady k m E R v) (hv : v ∈ S)
    (hu : u ∈ S) (mx : ∀ z ∈ S, mobile z ≤ Q) (att : mobile u = Q)
    (pl : 0 < L) (cap : Growth.Y k + Cut.factor k*Q ≤ L*Q)
    (slow : poolCost k L*speed k E R*(1+L) ≤ 1/2)
    (growth : m+2*(supplyCost k m*m/k 1) ≤ k 10) :
    Q ≤ 2*poolCost k L*inflow k m E v ∧
    Q ≤ 4*poolCost k L*reserveRate k m*v 0 := by
  obtain ⟨pd,pg,pb⟩ := delay_pos hk
  have pf : 0 < outputWeight k L := div_pos pb (by positivity)
  have pc := lt_min zero_lt_one (mul_pos (hk 10) pf)
  have hd : k 0*delayA k = 1 := by
    unfold delayA
    exact mul_one_div_cancel (hk 0).ne'
  have hg : k 2*delayZ k = 1+k 1*delayA k := mul_div_cancel₀ _ (hk 2).ne'
  have hb : k 4*delayT k = 1+k 3*delayZ k := mul_div_cancel₀ _ (hk 4).ne'
  have small : 2*outputWeight k L*L ≤ delayT k := by
    unfold outputWeight
    apply le_of_eq
    field_simp
  have est : Q ≤ poolCost k L*(inflow k m E v+speed k E R*((1+L)*Q)) :=
    adjustable_supply hk he hr hm hs hw hp hv hu mx att pb pg pd pf hd hg hb pc
      (min_le_left _ _) (min_le_right _ _) cap small
  have qn : 0 ≤ Q := by
    apply le_trans _ (mx v hv)
    unfold mobile
    linarith only [hp.1 0,hp.1 1,hp.1 2,hp.1 7]
  have l : Q ≤ 2*poolCost k L*inflow k m E v := by
    linarith only [est,mul_le_mul_of_nonneg_right slow qn]
  exact ⟨l,by linarith only [l,mul_le_mul_of_nonneg_left (reserve_bound hk he hm hp growth) (pool_cost_pos hk pl).le]⟩

#print axioms positive_pool

end
end GlobalEnvZ.Crossing.Net.SlowCore
