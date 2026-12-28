import NetSlowCoreThinRecovery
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


set_option maxHeartbeats 1800000 in
theorem adp_necessary (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (w : ExchangeWindow k P) (low : k 8*v 6 ≤ P^4*(k 9+k 10))
    (hu : u ∈ S) (bd : ∀ z ∈ S, mag5 (z-v) ≤ mag5 (u-v))
    (pos : 0 < mag5 (u-v))
    (pd : 0 < d) (slow : speed k E R ≤ d)
    (cap : ∀ z ∈ S, mobile z ≤ d*Growth.Y k)
    (small : Cut.factor k*d ≤ 1)
    (tiny : 2*(9+2*Cut.factor k)*swingCost P*d < 1) :
    ∃ z ∈ S, (IsMinOn (Critical.W k) S z ∨ IsMaxOn (Critical.W k) S z) ∧
      driftWeight k m v * mag5 (u-v) <
      2*(k 8*Critical.β k*Growth.Y k)*|z 0-v 0| := by
  by_contra! bad
  have py := Growth.Y_pos hk
  have pc := (Critical.coeff hk).2.2.2
  have err (z) (hz : z ∈ S) (ex : IsMinOn (Critical.W k) S z ∨ IsMaxOn (Critical.W k) S z) :
      |k 8*Critical.β k*(z 0-v 0)*(z 6-Growth.Y k)| ≤
        driftWeight k m v * mag5 (u-v)/2 := by
    have y := active hk he hm hs hw z hz
    have l : |z 6-Growth.Y k| ≤ Growth.Y k := by
      apply abs_le.mpr
      constructor
      · linarith only [hs.nonneg z hz 6]
      linarith only [y,mul_le_mul_of_nonneg_left (cap z hz) (Cut.factor_pos hk).le,
        mul_le_mul_of_nonneg_right small py.le]
    rw [abs_mul,abs_mul,abs_of_pos pc]
    linarith only [bad z hz ex,mul_le_mul_of_nonneg_left l
      (mul_nonneg pc.le (abs_nonneg (z 0-v 0)))]
  have bounds := thin_swing hk w hs hm hp tp low bd hu pd slow cap
  have c := drift_recovery hk hm hs hp tp bounds err hu
  have pw : 0 < driftWeight k m v :=
    add_pos_of_nonneg_of_pos hm (mul_pos pc (hp.1 0))
  linarith only [c,mul_lt_mul_of_pos_right tiny (mul_pos pw pos)]

#print axioms adp_necessary
end
end GlobalEnvZ.Crossing.Net.SlowCore
