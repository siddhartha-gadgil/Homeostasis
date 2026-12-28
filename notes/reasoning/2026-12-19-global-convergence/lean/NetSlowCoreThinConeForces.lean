import NetSlowCoreThinConeSensor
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


variable {ω : ℝ}

set_option maxHeartbeats 1800000 in
theorem cone_forces (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (low : k 8*v 6 ≤ 2*P^4*(k 9+k 10))
    (small : k 8*u 0 ≤ (k 9+k 10)*t)
    (pq : 0 < q) (pt : 0 < t) (pw : 0 < ω)
    (gg : 2*P*g ≤ 1) (qg : q*coneTop P ≤ g)
    (ts : t*(7*coneTop P) ≤ 1)
    (os : 8*t*k 10*coneBase P ≤ q)
    (j1 : k 7 ≤ g*ω) (j2 : 8*t*k 7 ≤ q*ω)
    (ex : 2*q ≤ k 6+k 7 ∨ (2*ω ≤ t ∧ 2*q ≤ k 5*(u 4+v 3+v 4+u 3)/2))
    (sl : ω ≤ t ∨ 2*ω*k 5*(R+E) ≤ t*(k 6+k 7)) :
    ConeForces (coneWeights P) ω t 0 m q (u-v) (vel k m E R u v) := by
  intro D pd y _ bd
  have wc : |ω*(u-v) 5| ≤ D := by
    have e : |ω*(u-v) 5| ≤ 1*D := bd 4
    simpa using e
  have c := wc
  rw [abs_mul,abs_of_pos pw] at c
  rw [abs_mul,abs_of_pos pt] at y
  have fl : k 7*|(u-v) 5| ≤ g*D := by
    have pg := pos_of_mul_pos_left ((hk 7).trans_le j1) pw.le
    linarith only [mul_le_mul_of_nonneg_right j1 (abs_nonneg ((u-v) 5)),
      mul_le_mul_of_nonneg_left c pg.le]
  have h : |(u-v) 7| ≤ coneBase P*D := bd 0
  refine ⟨?_,by rw [zero_mul,abs_zero]; positivity,?_⟩
  · have e : Cut.total (vel k m E R u v)+m*Cut.total (u-v) =
        k 7*(u-v) 5-k 10*(u-v) 7 := by
      simp [vel,velocity,envz_field,Cut.total]; ring
    rw [e,abs_mul,abs_of_pos pt]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) pt.le).trans
    rw [abs_mul,abs_mul,abs_of_pos (hk 7),abs_of_pos (hk 10)]
    linarith only [mul_le_mul_of_nonneg_right j2 (abs_nonneg ((u-v) 5)),
      mul_le_mul_of_nonneg_left c pq.le,mul_le_mul_of_nonneg_right os pd.le,
      mul_le_mul_of_nonneg_left h (mul_pos pt (hk 10)).le]
  intro i eq
  by_cases ne : i = 4
  · subst i
    change |ω*(u-v) 5| = 1*D at eq
    rw [one_mul] at eq
    have cmp : t*max (size (u-v)) |Cut.total (u-v)| ≤ ω*|(u-v) 5| := by
      rw [← abs_of_pos pw,← abs_mul,eq,mul_max_of_nonneg _ _ pt.le]
      apply max_le _ y
      linarith only [mul_le_mul_of_nonneg_left (cone_size w.unit pd.le bd) pt.le,
        mul_le_mul_of_nonneg_right ts pd.le]
    have r := c_bound hk hs hu hv pw ex sl cmp
    have sg' : sg (ω*(u-v) 5) = sg ((u-v) 5) := by
      unfold sg
      by_cases hn : (u-v) 5 < 0
      · rw [ite_eq_left hn,ite_eq_left (mul_neg_of_pos_of_neg pw hn)]
      rw [ite_eq_right hn,ite_eq_right (not_lt.mpr (mul_nonneg pw.le (not_lt.mp hn)))]
    change sg (ω*(u-v) 5)*(ω*vel k m E R u v 5)+m*(1*D) ≤ -q*(1*D)
    rw [sg',one_mul,← eq,mul_left_comm]
    exact r
  have out : k 8*u 0*|Cut.total (u-v)| ≤ (k 9+k 10)*D := by
    linarith only [mul_le_mul_of_nonneg_right small (abs_nonneg (Cut.total (u-v))),
      mul_le_mul_of_nonneg_left y (add_pos (hk 9) (hk 10)).le]
  apply (cone_sensor hk w (hs.nonneg u hu 0) (hs.nonneg v hv 6) low pd.le out fl gg bd i ne eq).trans
  linarith only [mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (cone_weights w.unit i).2 pq.le).trans qg) pd.le]

#print axioms cone_forces
end
end GlobalEnvZ.Crossing.Net.SlowCore
