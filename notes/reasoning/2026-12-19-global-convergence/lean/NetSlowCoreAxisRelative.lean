import NetSlowCoreAxisBalance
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



theorem sensor_localize (pw : 1 ≤ W) (pl : 0 < l) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ} {v : Species},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 < m → Growth.PositiveSteady k m E R v → envzCons v = ![E,R] →
      k 8*E < ε*(k 9+k 10) → ¬ Cut.ClassGlobal k m E R →
      (1-l)*Growth.Y k < v 6 ∧ v 6 < Growth.Y k ∧ m < l*(k 8*Critical.β k*E) := by
  let t := min (1/4) (l/2)
  have pt : 0 < t := by unfold t; positivity
  have ht : t ≤ l/2 := min_le_right _ _
  obtain ⟨a,pa,below⟩ := scarce_sensor_below pw pt
  have p := zero_lt_one.trans_le pw
  let B := W*(W+W^2)*W^2
  have pb : 0 < B := by unfold B; positivity
  have po : 0 < outputLimit W := by unfold outputLimit; positivity
  refine ⟨min a (1/(4*outputLimit W*B)),lt_min pa (by positivity),?_⟩
  intro k m E R v hk w o he hr hm hp tp dose fail
  have d := add_pos (hk 9) (hk 10)
  have y := Growth.Y_pos hk
  have near : (1-t)*Growth.Y k < v 6 := lt_of_not_ge (fun h => fail
    (below hk w o he hr hm hp tp h
      (dose.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) d.le))))
  have b := dose.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) d.le)
  rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at b
  have ly := (window_output hk w y.le
    (show Growth.Y k ≤ W*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right pw y.le])).2
  have fac : Cut.factor k ≤ outputLimit W :=
    le_of_mul_le_mul_right (le_trans (le_add_of_nonneg_left y.le) ly) y
  have small : 4*Cut.factor k*E ≤ Growth.Y k := by
    apply le_of_mul_le_mul_left _ (mul_pos pb (hk 8))
    have rev : k 9+k 10 ≤ B*(k 8*Growth.Y k) := setpoint_reverse hk w o
    linarith only [b,rev,mul_le_mul_of_nonneg_right fac (mul_pos (mul_pos pb (hk 8)) he).le]
  obtain ⟨u,r⟩ := sensor_shortfall hk hm hp tp small near (min_le_left _ _)
  refine ⟨?_,u,?_⟩
  · linarith only [near,mul_le_mul_of_nonneg_right ht y.le,mul_pos pl y]
  linarith only [r,mul_le_mul_of_nonneg_right ht (mul_pos (Critical.coeff hk).2.2.2 he).le]

theorem relative_growth (pw : 1 ≤ W) (pl : 0 < l) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → k 8*E < ε*(k 9+k 10) →
      l*(k 8*Critical.β k*E) ≤ m → Cut.ClassGlobal k m E R := by
  obtain ⟨ε,pe,h⟩ := sensor_localize pw pl
  refine ⟨ε,pe,?_⟩
  intro k m E R hk w o he hr dose growth
  have hm := (mul_pos pl (mul_pos (Critical.coeff hk).2.2.2 he)).trans_le growth
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm.le (fun e => (hm.ne' e).elim)
  by_contra bad
  exact growth.not_gt (h hk w o he hr hm hp tp dose bad).2.2

#print axioms sensor_localize
#print axioms relative_growth
end
end GlobalEnvZ.Crossing.Net.SlowCore
