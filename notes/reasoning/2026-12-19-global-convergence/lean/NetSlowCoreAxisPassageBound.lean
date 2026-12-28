import NetSlowCoreAxisPassageTime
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

def passageCost (P q : ℝ) := P*(1+P*(1+P*q))
def passageCap (P q : ℝ) := 4*passageCost P q+P*(1+P*q)+2*q+P
def passageGain (P q : ℝ) := 1+passageCost P q+P^4

set_option maxHeartbeats 1800000 in
theorem passage_bound (hk : ∀ i, 0 < k i) (win : ExchangeWindow k P)
    (w : Passage k L) (pl : 0 < L) (pq : 0 < q) (lim : w.p-w.a ≤ q) :
    w.a ≤ passageCost P q ∧ w.M ≤ passageCap P q ∧ w.N ≤ passageGain P q := by
  have p := zero_lt_one.trans_le win.unit
  have hf := hk 4
  have y := add_pos (hk 3) hf
  have j := add_pos (hk 9) (hk 10)
  have b : 1+k 4*(w.p-w.a) ≤ 1+P*q := by
    linarith only [mul_le_mul_of_nonneg_left lim hf.le,mul_le_mul_of_nonneg_right win.f pq.le]
  have c : k 2 ≤ P*(k 3+k 4) := by linarith only [win.cd,mul_pos p hf]
  have t : k 2*(w.t-w.a) ≤ P*(1+P*q) := by
    apply le_of_mul_le_mul_left _ y
    linarith only [mul_le_mul_of_nonneg_left (w.fromATP.le.trans b) (hk 2).le,
      mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ 1+P*q)]
  have a : k 1*w.a ≤ 1+P*(1+P*q) := by linarith only [w.fromFree,t]
  have u : w.a ≤ passageCost P q := by
    unfold passageCost
    linarith only [mul_le_mul_of_nonneg_right win.b w.pos.1.le,mul_le_mul_of_nonneg_left a p.le]
  refine ⟨u,?_,?_⟩
  · have s : 1 ≤ P*(k 3+k 4) := by linarith only [win.fi,mul_pos p (hk 3)]
    have e : w.t-w.a ≤ P*(1+P*q) := by
      apply le_of_mul_le_mul_left _ y
      linarith only [w.fromATP,b,mul_le_mul_of_nonneg_right s (by positivity : 0 ≤ 1+P*q)]
    have h : w.h ≤ P := by
      apply le_of_mul_le_mul_left _ j
      linarith only [w.fromRemoval,win.oi,mul_pos p (hk 9)]
    have d : 0 < w.p-w.c := pos_of_mul_pos_right (w.fromDonor.symm ▸ zero_lt_one) pl.le
    unfold Passage.M passageCap
    linarith only [e,h,u,lim,d]
  unfold Passage.N passageGain passageCost
  linarith only [mul_le_mul_of_nonneg_right win.ab w.pos.1.le,mul_le_mul_of_nonneg_left a p.le,
    mul_le_mul_of_nonneg_right (setpoint_upper hk win) w.pos.2.2.2.2.le,
    congrArg (fun x => P^4*x) w.fromRemoval]

#print axioms passage_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore
