import NetSlowCoreAxisPassageDose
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


open Critical.Copy Critical.Copy.Passage
variable {δ : ℝ}

set_option maxHeartbeats 2400000 in
theorem passage_range (hk : ∀ i, 0 < k i) (win : ExchangeWindow k P)
    (o : k 10 ≤ P) (he : 0 < E) (hm : 0 ≤ m) (pd : 0 < δ) (ld : δ ≤ 1)
    (ps : 0 < s) (fast : s ≤ speed k E R)
    (near : Growth.Y k-δ*Growth.Y k/4 ≤ R)
    (eq : q = (2+8/δ)/s) (step : 0 < d) (sd : d ≤ 1) (dg : d*passageGain P q ≤ δ/2)
    (dose : k 8*E < δ/(2*passageBudget P q*passageSize P)*(k 9+k 10))
    (slow : m < d/3*(k 8*Critical.β k*E))
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (u : Species) (hu : u ∈ S) : |u 6-Growth.Y k| ≤ δ*Growth.Y k := by
  have pq : 0 < q := eq.symm ▸ (by positivity : 0 < (2+8/δ)/s)
  have p := zero_lt_one.trans_le win.unit
  have y := Growth.Y_pos hk
  have a := (Critical.coeff hk).2.2.2
  obtain ⟨small,budget⟩ := passage_dose hk win o he pq pd ld dose
  let L := k 5*(R-Growth.Y k+δ*Growth.Y k/2)
  have pl : 0 < L := mul_pos (hk 5) (by linarith only [near,mul_pos pd y])
  let w := Critical.Copy.passage hk pl
  have lim : w.p-w.a ≤ q := (passage_time hk ps pd fast small near rfl w).2.trans_eq eq.symm
  obtain ⟨_,cap,gain⟩ := passage_bound hk win w pl pq lim
  let ε := d*(k 8*Critical.β k*Growth.Y k)
  have pe : 0 < ε := mul_pos step (mul_pos a y)
  have ly := (window_output hk win y.le
    (show Growth.Y k ≤ P*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right win.unit y.le])).2
  have fac : Cut.factor k ≤ outputLimit P :=
    le_of_mul_le_mul_right (le_trans (le_add_of_nonneg_left y.le) ly) y
  obtain ⟨wa,wt,wp,wc,wh⟩ := w.pos
  have am : w.a ≤ w.M := by unfold Passage.M; linarith only [wt,wp,wc,wh]
  have b : (Cut.factor k + ε*w.M)*E ≤ δ*Growth.Y k/2 := by
    apply le_trans _ budget
    exact mul_le_mul_of_nonneg_right (add_le_add fac (mul_le_mul
      (passage_step hk win o sd) cap (wa.le.trans am) (pow_pos p 5).le)) he.le
  apply passage_trap hk he hm w pl (mul_pos pd y) pe le_rfl b ?_ ?_ hs hw u hu
  · unfold ε
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left gain step.le)
      (mul_pos a y).le,mul_le_mul_of_nonneg_left dg (mul_pos a y).le]
  have c : ε*E*w.a ≤ Growth.Y k := by
    linarith only [b,mul_le_mul_of_nonneg_left am (mul_pos pe he).le,
      mul_pos (Cut.factor_pos hk) he,mul_le_mul_of_nonneg_right ld y.le,y]
  have h : E+Growth.Y k+ε*E*w.a ≤ 3*Growth.Y k := by linarith only [small,c]
  apply (mul_le_mul_of_nonneg_left h hm).trans_lt
  unfold ε
  linarith only [mul_lt_mul_of_pos_right slow y]

#print axioms passage_range
end
end GlobalEnvZ.Crossing.Net.SlowCore
