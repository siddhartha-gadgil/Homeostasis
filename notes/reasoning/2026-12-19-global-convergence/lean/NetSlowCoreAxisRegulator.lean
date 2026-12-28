import NetSlowCoreAxisDrainUniform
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



theorem scarce_regulator (pp : 1 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : Nine.Rates} {E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → k 8*R < ε*(k 9+k 10) →
      R < Growth.Y k ∧ ∀ m : ℝ, 0 < m → Cut.ClassGlobal k m E R := by
  obtain ⟨a,pa,ratio⟩ := regulator_uniform pp
  obtain ⟨b,pb,both⟩ := drain_uniform pp
  have p := zero_lt_one.trans_le pp
  let B := P*(P+P^2)*P^2
  have pn : 0 < B := by unfold B; positivity
  let ε := min (1/B) (min a (a*b/(1+2*a)))
  have pe : 0 < ε := lt_min (by positivity) (lt_min pa (by positivity))
  have e1 : ε*B ≤ 1 := (le_div_iff₀ pn).mp (min_le_left _ _)
  have e2 : ε ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε*(1+2*a) ≤ a*b :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,pe,?_⟩
  intro k E R hk w o he hr dose
  have l := add_pos (hk 9) (hk 10)
  constructor
  · have f : k 9+k 10 ≤ B*(k 8*Growth.Y k) := setpoint_reverse hk w o
    apply lt_of_mul_lt_mul_left _ (hk 8).le
    linarith only [dose,mul_le_mul_of_nonneg_left f pe.le,
      mul_le_mul_of_nonneg_right e1 (mul_pos (hk 8) (Growth.Y_pos hk)).le]
  intro m hm
  rcases le_or_gt R (a*E) with r|r
  · exact ratio hk w o he hr hm (dose.trans_le (mul_le_mul_of_nonneg_right e2 l.le)) r
  apply both hk w o he hr hm
  apply lt_of_mul_lt_mul_left _ pa.le
  linarith only [mul_lt_mul_of_pos_left r (hk 8),
    mul_lt_mul_of_pos_right dose (by positivity : 0 < 1+2*a),
    mul_le_mul_of_nonneg_right e3 l.le]

#print axioms scarce_regulator

end
end GlobalEnvZ.Crossing.Net.SlowCore
