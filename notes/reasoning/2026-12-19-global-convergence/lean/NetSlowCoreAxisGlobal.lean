import NetSlowCoreAxisDosage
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


def axisWeak (P : ℝ) := axisCost P+32+16*P*spanCost P

theorem axis_test (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (hy : m = 0 → Growth.Y k < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (weak : k 8*R*axisWeak P < k 9+k 10)
    (pr : 16*axisCost P*R ≤ v 3) : Cut.ClassGlobal k m E R := by
  have p := zero_lt_one.trans_le w.unit
  have r := mul_pos (hk 8) hr
  have sc : 0 < spanCost P := by unfold spanCost carry; positivity
  have ac : 0 < axisCost P := lt_of_lt_of_le (by norm_num) (axis_cost w.unit)
  unfold axisWeak at weak
  have a : k 8*R*axisCost P < k 9+k 10 := by
    linarith only [weak,r,mul_pos (mul_pos r p) sc]
  have b : k 8*R*(32+16*P*spanCost P) ≤ k 9+k 10 := by
    linarith only [weak,mul_pos r ac]
  apply Cut.class_global hk he hr hm hy
  intro S hs _
  have eq (u) (hu : u ∈ S) := axis_core hk hm hs hp tp w o a b pr hu
  exact fun u hu z hz => (eq u hu).trans (eq z hz).symm

theorem regulator_axis (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y k < R)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (weak : k 8*R*axisWeak P < k 9+k 10)
    (dosage : axisRatio P*R ≤ E) : Cut.ClassGlobal k m E R := by
  rcases le_or_gt m (axisCeiling P) with sm|fast
  · obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm hy
    exact axis_test hk hm he hr hp tp hy w o weak (axis_dosage hk hm hp tp w o sm dosage)
  exact pool_global hk he hr hm ((axis_ceiling hk hm w o).trans_lt fast)

theorem regulator_uniform (pp : 1 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → k 8*R < ε*(k 9+k 10) → R ≤ ε*E →
      Cut.ClassGlobal k m E R := by
  have p := zero_lt_one.trans_le pp
  have ac : 0 < axisCost P := lt_of_lt_of_le (by norm_num) (axis_cost pp)
  have aw : 0 < axisWeak P := by unfold axisWeak spanCost carry; positivity
  have ar : 0 < axisRatio P := by unfold axisRatio axisMass axisATP axisCeiling; positivity
  refine ⟨min (1/axisWeak P) (1/axisRatio P),by positivity,?_⟩
  intro k m E R hk w o he hr pm a b
  apply regulator_axis hk pm.le he hr (fun h => False.elim (pm.ne' h)) w o
  · rw [← lt_div_iff₀ aw]
    apply a.trans_le
    simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right
      (min_le_left (1/axisWeak P) (1/axisRatio P)) (add_pos (hk 9) (hk 10)).le
  rw [mul_comm,← le_div_iff₀ ar]
  apply b.trans
  simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right
    (min_le_right (1/axisWeak P) (1/axisRatio P)) he.le

#print axioms axis_test
#print axioms regulator_axis
#print axioms regulator_uniform
end
end GlobalEnvZ.Crossing.Net.SlowCore
