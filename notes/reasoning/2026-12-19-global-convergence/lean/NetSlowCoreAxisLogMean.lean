import NetSlowCoreAxisLogAverage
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

theorem LogScale.mean (s : LogScale k θ c P p a b) {X : Copy.Rows}
    (pe : 0 < ε) (le : ε ≤ 1) (bx : ∀ i, 0 ≤ X i ∧ X i ≤ 2) (h : X 4 ≤ 2*θ) :
    0 < logMean P θ p a b ε X ∧
    (∃ j, logMean P θ p a b ε X ≤ logRead θ ε X j) ∧
    ∀ i, c*logRead θ ε X i ≤ 4*P*logMean P θ p a b ε X := by
  have pp := zero_lt_one.trans_le s.unit
  have d := log_read_bounds (s.cp.trans_le s.theta) le bx h
  have q (i) := lt_of_lt_of_le (by positivity : 0 < ε/3) (d i).1
  have t (i) := mul_pos (s.cp.trans_le (s.bounds i).1) (q i)
  unfold logMean
  have r : 0 < 4*P := by positivity
  refine ⟨div_pos (Finset.sum_pos (fun i _ => t i) Finset.univ_nonempty) r,?_,?_⟩
  · obtain ⟨j,mx⟩ := Finite.exists_max (logRead θ ε X)
    refine ⟨j,?_⟩
    rw [div_le_iff₀ r]
    have e (i) := mul_le_mul (s.bounds i).2 (mx i) (q i).le pp.le
    rw [Fin.sum_univ_four]
    linarith only [e 0,e 1,e 2,e 3]
  intro i
  rw [mul_div_cancel₀ _ r.ne']
  exact (mul_le_mul_of_nonneg_right (s.bounds i).1 (q i).le).trans
    (Finset.single_le_sum (f := fun j => logMass θ p a b j*logRead θ ε X j)
      (fun j _ => (t j).le) (Finset.mem_univ i))

theorem log_path {X : ℝ → Copy.Rows} {Y : Copy.Rows} (ε θ p a b P : ℝ)
    (h : ∀ i, HasDerivAt (fun t => X t i) (Y i) 0) :
    HasDerivAt (fun t => logMean P θ p a b ε (X t)) (logMean P θ p a b 0 Y) 0 ∧
    ∀ i, HasDerivAt (fun t => logRead θ ε (X t) i) (logRead θ 0 Y i) 0 := by
  have r (i) : HasDerivAt (fun t => logRead θ ε (X t) i) (logRead θ 0 Y i) 0 := by
    fin_cases i <;> norm_num [logRead]
    · exact (((h 4).div_const θ).add_const ε).div_const 3
    · exact ((h 2).add_const ε).div_const 3
    · exact ((h 1).add_const ε).div_const 3
    exact ((h 3).add_const ε).div_const 3
  refine ⟨?_,r⟩
  have g (i) := (r i).const_mul (logMass θ p a b i)
  simp only [logMean,Fin.sum_univ_four]
  exact ((((g 0).add (g 1)).add (g 2)).add (g 3)).div_const _

#print axioms LogScale.mean
#print axioms log_path

end
end GlobalEnvZ.Crossing.Net.SlowCore
