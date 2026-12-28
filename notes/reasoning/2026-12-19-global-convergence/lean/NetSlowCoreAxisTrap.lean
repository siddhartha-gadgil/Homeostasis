import NetSlowCoreAxisRelative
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

theorem passage_trap (hk : ∀ i, 0 < k i) (hE : 0 < E) (hm : 0 ≤ m)
    (w : Passage k L) (rate : 0 < L) (width : 0 < B) (step : 0 < ε)
    (acceptor : L ≤ k 5 * (R-Growth.Y k+B/2))
    (sensor : (Cut.factor k + ε * w.M) * E ≤ B / 2)
    (tilt : ε * w.N ≤ k 8 * Critical.β k * (B / 2))
    (growth : m * (E + Growth.Y k + ε * E * w.a) < ε * E)
    (hS : Core k m E R S)
    (hb : m = 0 → ∀ z ∈ S, 0 < Critical.W k z) (x : State) (hx : x ∈ S) :
    |x 6 - Growth.Y k| ≤ B := by
  let V := fun u => Critical.W k u + ε * w.G u
  have cv : Continuous V := by unfold V Critical.W Passage.G; fun_prop
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ cv.continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have he : IsLocalMax (fun t => V (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact hmax (hcl t)
  have der := he.hasDerivAt_eq_zero ((W_deriv g _ 0 (hasDerivAt_pi.mp (dg 0))).add
    ((w.derivative (dg 0)).const_mul ε))
  rw [hg,Critical.drift hk] at der
  have hn := hS.nonneg z hz
  have ht := hS.totals z hz
  have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun ht 1
  have hu := (Critical.Copy.comparison hk z hn ht).2
  have hv := w.bounds z hn ht
  have hl : R - x 6 ≤ V z := by
    apply le_trans _ (show V x ≤ V z from hmax hx)
    exact (Critical.Copy.comparison hk _ (hS.nonneg x hx) (hS.totals _ hx)).1.trans
      (le_add_of_nonneg_right (mul_nonneg step.le
        (w.bounds x (hS.nonneg x hx) (hS.totals _ hx)).1))
  unfold V at hl
  rw [abs_le]
  constructor
  · by_contra! hh
    have hp := mul_le_mul_of_nonneg_left hv.2 step.le
    have h₄ : R-Growth.Y k+B/2 ≤ z 4 := by linarith only [hh,hl,hu,hp,sensor]
    have h₆ : z 6 ≤ Growth.Y k - B / 2 := by
      linarith only [hh,hl,hu,hp,sensor,hr,hn 5,hn 7]
    have hW : E + R - Critical.W k z ≤ E + Growth.Y k := by
      linarith only [hl,hh,hp,sensor,width,mul_pos (Cut.factor_pos hk) hE]
    have hG := w.drift_le hk rate hm z hn ht
      (acceptor.trans (mul_le_mul_of_nonneg_left h₄ (hk 5).le)) (by linarith [width])
    linarith only [der,growth,mul_le_mul_of_nonneg_left hG step.le,
      mul_le_mul_of_nonneg_left hW hm,mul_le_mul_of_nonneg_right tilt (hn 0),
      mul_le_mul_of_nonneg_right h₆ (mul_nonneg (Critical.coeff hk).2.2.2.le (hn 0))]
  have hM : 0 ≤ w.M := by
    obtain ⟨ha,ht,hp,hc,hh⟩ := w.pos
    unfold Passage.M
    positivity
  linarith only [(Cut.acceptor hk hE hm hS hb x hx).2,sensor,width,
    mul_nonneg (mul_nonneg step.le hM) hE.le]


#print axioms passage_trap
end
end GlobalEnvZ.Crossing.Net.SlowCore
