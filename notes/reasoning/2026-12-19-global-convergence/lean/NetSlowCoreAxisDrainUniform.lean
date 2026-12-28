import NetSlowCoreAxisDrainWindow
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



set_option maxHeartbeats 2500000 in
theorem drain_uniform (pp : 1 ≤ P) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → k 8*(E+2*R) < ε*(k 9+k 10) →
      Cut.ClassGlobal k m E R := by
  obtain ⟨δ,pδ,slow⟩ := positive_uniform pp
  have p := zero_lt_one.trans_le pp
  have ps : 0 < drainSpan P := by unfold drainSpan; positivity
  let d := min (δ/2) (1/drainSpan P)
  have pd : 0 < d := lt_min (by positivity) (by positivity)
  have small : d*drainSpan P ≤ 1 := (le_div_iff₀ ps).mp (min_le_right _ _)
  let B := P*(P+P^2)*P^2
  have pb : 0 < B := by unfold B; positivity
  have pc : 0 < centerSlope P := by unfold centerSlope; positivity
  have pf : 0 < drainBound P := by unfold drainBound; positivity
  let ε := min (1/(16*B)) (d/(2*centerSlope P*drainBound P))
  have pe : 0 < ε := lt_min (by positivity) (by positivity)
  have e1 : ε*(16*B) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have e2 : ε*(2*centerSlope P*drainBound P) ≤ d :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨ε,pe,?_⟩
  intro k m E R hk w o he hr hm dose
  rcases lt_or_ge (speed k E R) δ with s|s
  · exact slow hk w o he hr hm s
  have j : 2*d ≤ k 7 := by
    have t : δ ≤ k 7 := s.trans (min_le_left _ _)
    linarith only [t,show d ≤ δ/2 from min_le_left _ _]
  have hd := drain_window hk w pd small j
  have a := hk 8
  have y := Growth.Y_pos hk
  have l := add_pos (hk 9) (hk 10)
  have low : 16*R ≤ Growth.Y k := by
    have t : k 9+k 10 ≤ B*(k 8*Growth.Y k) := setpoint_reverse hk w o
    apply le_of_mul_le_mul_left _ a
    linarith only [mul_le_mul_of_nonneg_left t pe.le,dose,mul_pos a he,mul_pos a hr,
      mul_le_mul_of_nonneg_right e1 (mul_pos a y).le]
  apply drain_global hk hm he hr hd low
  have c := center_slope hk hm.le w o
  have f := drain_bound hk w
  have u := (center_pos hk hm.le).2
  apply lt_of_mul_lt_mul_right _ l.le
  have b := mul_le_mul_of_nonneg_left f (mul_pos u l).le
  have g := mul_le_mul_of_nonneg_right c pf.le
  linarith only [mul_le_mul_of_nonneg_right (b.trans g) (by positivity : 0 ≤ E+2*R),
    mul_lt_mul_of_pos_right dose (mul_pos pc pf),mul_le_mul_of_nonneg_right e2 l.le]

#print axioms drain_uniform

end
end GlobalEnvZ.Crossing.Net.SlowCore
