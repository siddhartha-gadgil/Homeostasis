import NetSlowCoreThinConeGlobal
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
theorem free_linear (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hu : u ∈ S) (eq : h = m+k 7)
    (pq : 1 ≤ q) (sm : 32*q*C*h ≤ 1)
    (bound : mobile u ≤ C*h*E) (large : 64*q^2*h ≤ k 5*E) :
    2*(q*h) ≤ k 5*(u 3+u 4) := by
  have ph : 0 < h := eq.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have p := zero_lt_one.trans_le pq
  let D := 1/(16*q*h)
  have pd : 0 < D := by unfold D; positivity
  have e : 16*q*h*D = 1 := mul_div_cancel₀ _ (by positivity : 16*q*h ≠ 0)
  apply free_floor hk hm he hs hu eq (by positivity : 0 < 64*q^2*h) large pd _ _ _ bound
  · linarith only [e,mul_le_mul_of_nonneg_right pq (mul_pos ph pd).le]
  · linarith only [congrArg (fun r => r^2) e]
  linarith only [mul_le_mul_of_nonneg_left sm p.le,congrArg (fun r => q*r) e]

#print axioms free_linear
end
end GlobalEnvZ.Crossing.Net.SlowCore
