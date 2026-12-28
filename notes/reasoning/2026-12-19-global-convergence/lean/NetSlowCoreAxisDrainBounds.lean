import NetSlowCoreAxisDrainForm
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



theorem drain_bounds (hk : ∀ i, 0 < k i) (n : ∀ i, 0 ≤ u i) :
    u 0 ≤ drainPool k u ∧ drainPool k u ≤ drainCost k*mobile u ∧
    drainPool k u+2*u 4 ≤ drainAll k u ∧
    drainAll k u ≤ drainCost k*(mobile u+u 5)+2*u 4 := by
  obtain ⟨p,t,b,_⟩ := Critical.coeff hk
  have h : Critical.β k ≤ 1 := by
    unfold Critical.β
    rw [div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith only [hk 9]
  have l : Critical.τ k ≤ 1 := by
    unfold Critical.τ
    rw [div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith only [hk 4]
  have a : u 0 ≤ drainPool k u := by
    unfold drainPool
    linarith only [n 1,n 2,n 7,mul_nonneg p.le (n 0),mul_nonneg p.le (n 7),
      mul_nonneg t.le (n 2),mul_nonneg b.le (n 7)]
  have e : drainPool k u ≤ drainCost k*mobile u := by
    unfold drainPool drainCost mobile
    linarith only [n 0,n 1,n 2,n 7,mul_nonneg p.le (n 0),mul_nonneg p.le (n 1),
      mul_nonneg p.le (n 2),mul_nonneg p.le (n 7),mul_le_mul_of_nonneg_right h (n 7),
      mul_le_mul_of_nonneg_right l (n 2)]
  have j := hk 7
  have i := hk 6
  have r : k 7/(2*(k 6+k 7)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [i,j]
  have d : 0 ≤ drainWeight k := by unfold drainWeight; linarith only [r]
  have f : drainWeight k ≤ drainCost k := by
    unfold drainWeight drainCost
    linarith only [p,show 0 < k 7/(2*(k 6+k 7)) by positivity]
  unfold drainAll
  exact ⟨a,e,by linarith only [mul_nonneg d (n 5)],
    by linarith only [e,mul_le_mul_of_nonneg_right f (n 5)]⟩

#print axioms drain_bounds

end
end GlobalEnvZ.Crossing.Net.SlowCore
