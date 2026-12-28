import NetSlowCoreAxisLogRows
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}

def logMean (P θ p a b ε : ℝ) (X : Copy.Rows) :=
  (∑ i, logMass θ p a b i*logRead θ ε X i)/(4*P)

set_option maxHeartbeats 2200000 in
theorem LogScale.chain (hk : ∀ i, 0 < k i) (s : LogScale k θ c P p a b) {X Y : Copy.Rows}
    (pe : 0 < ε) (le : ε ≤ 1) (bx : ∀ i, 0 ≤ X i ∧ X i ≤ 2) (h : X 4 ≤ 2*θ)
    (err : ∀ i, i ≠ 5 → |Y i-Center.field k θ 0 0 X i| ≤ ε) :
    LogChain c (2*P) (logMass θ p a b) (logRead θ ε X) (logRead θ 0 Y) ∧
    logMean P θ p a b 0 Y ≤ 1 := by
  obtain ⟨d,e,f,g⟩ := s.rows err
  have pt := s.cp.trans_le s.theta
  have pp := zero_lt_one.trans_le s.unit
  have v (i) := mul_le_mul_of_nonneg_left (log_read_bounds pt le bx h i).1 pp.le
  have r := mul_pos (hk 1) (Critical.coeff hk).1
  have u := mul_nonneg r.le (bx 0).1
  have l := mul_le_mul_of_nonneg_right s.load (bx 1).1
  constructor
  · refine ⟨_,_,_,s.arm,s.link,s.side,?_,?_,?_,?_⟩
    · linarith only [abs_le.mp d,v 0,mul_pos pp pe]
    · linarith only [abs_le.mp e,v 1,mul_pos pp pe]
    · have z : X 1/3 ≤ logRead θ ε X 2 := by norm_num [logRead]; linarith
      linarith only [abs_le.mp f,v 2,u,l,mul_le_mul_of_nonneg_left z pp.le]
    linarith only [abs_le.mp g,v 3,mul_pos pp pe]
  unfold logMean
  rw [div_le_iff₀ (by positivity),Fin.sum_univ_four]
  linarith only [abs_le.mp d,abs_le.mp e,abs_le.mp f,abs_le.mp g,
    mul_le_mul s.load (bx 0).2 (bx 0).1 pp.le,mul_nonneg r.le (bx 1).1,
    mul_le_mul_of_nonneg_left le pp.le,pp]

#print axioms LogScale.chain

end
end GlobalEnvZ.Crossing.Net.SlowCore
