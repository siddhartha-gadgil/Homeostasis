import NetSlowCoreThinPlanarCore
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


def effectiveRates (k : Nine.Rates) : Nine.Rates :=
  fun i => if i = 8 then Critical.β k*k 8 else k i

theorem effective_pos (hk : ∀ i, 0 < k i) : ∀ i, 0 < effectiveRates k i := by
  intro i
  unfold effectiveRates
  split
  · exact mul_pos (Critical.coeff hk).2.2.1 (hk 8)
  exact hk i

def effectiveMass (P : ℝ) := mobileSlope P*P^5
def effectivePool (P : ℝ) := (2*P+1)*effectiveMass P+driftCost (2*P)

set_option maxHeartbeats 1500000 in
theorem effective_scale (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (pm : 0 < m)
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (hs : Core k m E R S) (sm : m ≤ 1) (ml : m ≤ driftCost (2*P)*speed k E R)
    (cap : ∀ z ∈ S, mobile z ≤ mobileSlope P*speed k E R*Growth.Y k)
    (hu : u ∈ S) (y : Cut.total u ≤ 3*Growth.Y k) :
    Scale (effectiveRates k) m (effectiveMass P) (effectivePool P) (3*P^5) u := by
  have p := zero_lt_one.trans_le w.unit
  have mc := (cone_limits w.unit).1
  have dc := driftCost_pos (show 1 ≤ 2*P by linarith only [w.unit])
  have pe := speed_pos hk he hr
  have sj : speed k E R ≤ k 7 := min_le_left _ _
  have pc := (Critical.coeff hk).2.2.2
  have d := drift_ceiling hk w o
  have ac : 0 < effectiveMass P := by unfold effectiveMass; positivity
  have mass : Critical.β k*k 8*(mobileSlope P*speed k E R*Growth.Y k) ≤ effectiveMass P*k 7 := by
    unfold effectiveMass
    linarith only [mul_le_mul_of_nonneg_left d (mul_pos mc pe).le,
      mul_le_mul_of_nonneg_left sj (mul_pos mc (pow_pos p 5)).le]
  refine ⟨?_,?_,?_,?_⟩
  · change Critical.β k*k 8*mobile u ≤ effectiveMass P*k 7
    linarith only [mass,mul_le_mul_of_nonneg_left (cap u hu) pc.le]
  · change Critical.β k*k 8*Cut.total u ≤ 3*P^5
    linarith only [d,mul_le_mul_of_nonneg_left y pc.le]
  · change Critical.β k*k 8*u 5 ≤ effectivePool P
    have b := thin_delivery hk pm.le hs cap hu
    unfold thinCost at b
    apply le_of_mul_le_mul_right _ (hk 7)
    unfold effectivePool
    have l : k 4+k 10+m ≤ 2*P+1 := by linarith only [w.f,o,sm]
    have n := mul_pos (mul_pos mc pe) (Growth.Y_pos hk)
    linarith only [mul_le_mul_of_nonneg_left b pc.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l n.le) pc.le,
      mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ 2*P+1),
      mul_nonneg (mul_pos pc pm).le (hs.nonneg u hu 5),mul_pos dc (hk 7)]
  change m ≤ effectivePool P*k 7
  unfold effectivePool
  linarith only [ml,mul_le_mul_of_nonneg_left sj dc.le,
    mul_pos (mul_pos (by positivity : 0 < 2*P+1) ac) (hk 7)]

#print axioms effective_scale
end
end GlobalEnvZ.Crossing.Net.SlowCore
