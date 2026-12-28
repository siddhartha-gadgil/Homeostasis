import NetSlowCoreAxisPassageRange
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

theorem trap_uniform (pw : 1 ≤ P) (pd : 0 < δ) :
    ∃ ε > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      k 8*E < ε*(k 9+k 10) → ¬ Cut.ClassGlobal k m E R →
      ∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      ∀ u ∈ S, |u 6-Growth.Y k| ≤ δ*Growth.Y k := by
  have p := zero_lt_one.trans_le pw
  obtain ⟨s,ps,slow⟩ := uniform_slow_transfer pw
  let t := min δ 1
  have pt : 0 < t := lt_min pd zero_lt_one
  let q := (2+8/t)/s
  have pq : 0 < q := by unfold q; positivity
  have pg : 0 < passageGain P q := by unfold passageGain passageCost; positivity
  let d := min 1 (t/2/passageGain P q)
  have step : 0 < d := by unfold d; positivity
  have dg : d*passageGain P q ≤ t/2 := (le_div_iff₀ pg).mp (min_le_right _ _)
  let l := min (t/4) (d/3)
  have pl : 0 < l := by unfold l; positivity
  obtain ⟨a,pa,loc⟩ := sensor_localize pw pl
  have pc : 0 < passageBudget P q := by
    unfold passageBudget outputLimit passageCap passageCost
    positivity
  have pb : 0 < passageSize P := by unfold passageSize; positivity
  refine ⟨min a (t/(2*passageBudget P q*passageSize P)),lt_min pa (by positivity),?_⟩
  intro k m E R hk w o he hr hm hy dose bad S hs hw u hu
  have y := Growth.Y_pos hk
  have n := add_pos (hk 9) (hk 10)
  have fast : s ≤ speed k E R := le_of_not_gt (fun h => bad (slow hk w o he hr hm hy h))
  have cond : Growth.Y k-t*Growth.Y k/4 ≤ R ∧ m < d/3*(k 8*Critical.β k*E) := by
    rcases hm.eq_or_lt with e|g
    · rw [← e]
      exact ⟨by linarith only [hy e.symm,mul_pos pt y],
        mul_pos (by positivity) (mul_pos (Critical.coeff hk).2.2.2 he)⟩
    obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm hy
    obtain ⟨lo,_,b⟩ := loc hk w o he hr g hp tp
      (dose.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) n.le)) bad
    have r : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    refine ⟨?_,b.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (mul_pos (Critical.coeff hk).2.2.2 he).le)⟩
    linarith only [lo,r,hp.1 4,hp.1 5,hp.1 7,
      mul_le_mul_of_nonneg_right (show l ≤ t/4 from min_le_left _ _) y.le]
  exact (passage_range hk w o he hm pt (min_le_right _ _) ps fast cond.1 rfl
    step (min_le_left _ _) dg (dose.trans_le (mul_le_mul_of_nonneg_right
      (min_le_right _ _) n.le)) cond.2 hs hw u hu).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) y.le)

#print axioms trap_uniform
end
end GlobalEnvZ.Crossing.Net.SlowCore
