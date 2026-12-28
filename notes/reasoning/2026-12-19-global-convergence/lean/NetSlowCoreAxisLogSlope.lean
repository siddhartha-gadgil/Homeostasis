import NetSlowCoreAxisLogWindow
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

set_option maxHeartbeats 1800000 in
theorem LogScale.slope (s : LogScale k θ c P p a b) {X Y : Copy.Rows}
    (load : l ≤ k 1*Sensor.ratio k) (pe : 0 < ε) (le : ε ≤ 1)
    (bx : ∀ i, 0 ≤ X i ∧ X i ≤ 2) (h : X 4 ≤ 2*θ)
    (err : ∀ i, i ≠ 5 → |Y i-Center.field k θ 0 0 X i| ≤ ε) :
    l/(12*P)*X 0 - (P/c)*logMean P θ p a b ε X - ε ≤ logMean P θ p a b 0 Y ∧
    logMean P θ p a b 0 Y ≤ X 0 - l/(12*P)*X 1 + ε := by
  obtain ⟨d,e,f,g⟩ := s.rows err
  have pp := zero_lt_one.trans_le s.unit
  have pc := s.cp
  have u := (s.mean pe le bx h).2.2 2
  have v : X 1/3 ≤ logRead θ ε X 2 := by norm_num [logRead]; linarith
  have t : X 1 ≤ 12*(P/c)*logMean P θ p a b ε X := by
    apply le_of_mul_le_mul_left _ pc
    have i : c*(12*(P/c)*logMean P θ p a b ε X) = 12*P*logMean P θ p a b ε X := by
      field_simp
    rw [i]
    linarith only [u,mul_le_mul_of_nonneg_left v pc.le]
  have q := mul_le_mul_of_nonneg_right load (bx 0).1
  have r := mul_le_mul_of_nonneg_right load (bx 1).1
  have z := (mul_le_mul_of_nonneg_right s.load (bx 1).1).trans
    (mul_le_mul_of_nonneg_left t pp.le)
  have x := mul_le_mul_of_nonneg_right s.load (bx 0).1
  have w (i : Copy.Row) : l/(12*P)*X i*(4*P) = l*X i/3 := by field_simp; ring
  simp only [logMean, Fin.sum_univ_four] at z ⊢
  constructor
  · rw [le_div_iff₀ (by positivity),sub_mul,sub_mul,w]
    linarith only [q,z,abs_le.mp d,abs_le.mp e,abs_le.mp f,abs_le.mp g,mul_pos pp pe]
  rw [div_le_iff₀ (by positivity),add_mul,sub_mul,w]
  linarith only [r,x,abs_le.mp d,abs_le.mp e,abs_le.mp f,abs_le.mp g,mul_pos pp pe,
    mul_nonneg pp.le (bx 0).1]

#print axioms LogScale.slope
end
end GlobalEnvZ.Crossing.Net.SlowCore
