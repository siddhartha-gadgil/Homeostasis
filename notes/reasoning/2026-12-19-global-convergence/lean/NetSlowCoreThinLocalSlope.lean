import NetSlowCoreThinLocalExit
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


def localSlope (P : ℝ) :=
  64*(2*exitSlope P+driftCost (2*P)+captureSlope P+
    captureSlope P*(2*P*freeCost P)+captureSlope P*(1+3*P^5*delayLimit P))

theorem local_slope (pp : 1 ≤ P) :
    0 < localSlope P ∧
    2*exitSlope P+driftCost (2*P) ≤ localSlope P/64 ∧
    captureSlope P ≤ localSlope P/64 ∧
    captureSlope P*(2*P*freeCost P) ≤ localSlope P ∧
    captureSlope P*(1+3*P^5*delayLimit P) ≤ localSlope P/32 := by
  have p := zero_lt_one.trans_le pp
  have e := (cone_limits pp).2.2.1
  have d := driftCost_pos (show 1 ≤ 2*P by linarith)
  have c : 0 < captureSlope P := by unfold captureSlope; positivity
  have f : 0 < freeCost P := by unfold freeCost spanCost carry; positivity
  have l : 0 < delayLimit P := by unfold delayLimit; positivity
  have a : 0 < captureSlope P*(2*P*freeCost P) := by positivity
  have b : 0 < captureSlope P*(1+3*P^5*delayLimit P) := by positivity
  unfold localSlope
  repeat' apply And.intro
  all_goals linarith only [e,d,c,a,b]

theorem small_pool (hk : ∀ i, 0 < k i) (he : 0 < E) (pm : 0 < m)
    (w : ExchangeWindow k P) (hs : Core k m E R S)
    (lim : outputLimit P*(mobileSlope P*speed k E R) ≤ 1)
    (cap : ∀ z ∈ S, mobile z ≤ mobileSlope P*speed k E R*Growth.Y k)
    (hu : u ∈ S) : u 6 ≤ 2*Growth.Y k ∧ Cut.total u ≤ 3*Growth.Y k := by
  have py := Growth.Y_pos hk
  have hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z := fun e => False.elim (pm.ne' e)
  obtain ⟨p,ly⟩ := window_output hk w py.le
    (show Growth.Y k ≤ P*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right w.unit py.le])
  have fac : Cut.factor k ≤ outputLimit P :=
    le_of_mul_le_mul_right (le_trans (le_add_of_nonneg_left py.le) ly) py
  have n := hs.nonneg u hu
  have h : u 7 ≤ mobile u := by unfold mobile; linarith only [n 0,n 1,n 2]
  have a := (n 7).trans h
  have b : outputLimit P*mobile u ≤ Growth.Y k := by
    linarith only [mul_le_mul_of_nonneg_left (cap u hu) (zero_le_one.trans p),
      mul_le_mul_of_nonneg_right lim py.le]
  unfold Cut.total
  constructor <;> linarith only [active hk he pm.le hs hw u hu,b,h,
    mul_le_mul_of_nonneg_right p a,mul_le_mul_of_nonneg_right fac a]

#print axioms local_slope
#print axioms small_pool
end
end GlobalEnvZ.Crossing.Net.SlowCore
