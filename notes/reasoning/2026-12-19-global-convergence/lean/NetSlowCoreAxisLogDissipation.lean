import NetSlowCoreAxisLogEdge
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
theorem log_dissipation {p f g : Fin 4 → ℝ} (pc : 0 < c)
    (pf : ∀ i, 0 < f i) (ch : LogChain c L p f g)
    (i j : Fin 4) (e : chainEdge i j) :
    c*(f i/f j)-(4*L+2*c) ≤ ∑ k, p k*(g k/f k) := by
  obtain ⟨a,b,d,pa,pb,pd,r,s,t,u⟩ := ch.lower
  have h := div_le_div_of_nonneg_right r (pf 0).le
  have l := div_le_div_of_nonneg_right s (pf 1).le
  have m := div_le_div_of_nonneg_right t (pf 2).le
  have n := div_le_div_of_nonneg_right u (pf 3).le
  simp only [sub_div,add_div,mul_div_cancel_right₀ _ (pf 0).ne',
    mul_div_cancel_right₀ _ (pf 1).ne',mul_div_cancel_right₀ _ (pf 2).ne',
    mul_div_cancel_right₀ _ (pf 3).ne'] at h l m n
  have bound : logDrop a (f 0) (f 1)+logDrop b (f 1) (f 2)+logDrop d (f 2) (f 3)-4*L ≤
      ∑ k, p k*(g k/f k) := by
    rw [Fin.sum_univ_four]
    simp only [← mul_div_assoc,logDrop]
    linarith only [h,l,m,n]
  apply le_trans _ bound
  have x := log_drop (pf 0) (pf 1) pc pa
  have y := log_drop (pf 1) (pf 2) pc pb
  have z := log_drop (pf 2) (pf 3) pc pd
  fin_cases i <;> fin_cases j <;> norm_num [chainEdge] at e <;> norm_num <;> linarith only [x,y,z]

#print axioms log_dissipation

end
end GlobalEnvZ.Crossing.Net.SlowCore
