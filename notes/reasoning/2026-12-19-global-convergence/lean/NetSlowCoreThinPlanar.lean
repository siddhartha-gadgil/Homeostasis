import NetSlowCoreThinLocalRate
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
theorem planar_forces (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (hs : Core k m E R S) (hu : u ∈ S) (hv : v ∈ S)
    (low : k 8*v 6 ≤ 2*P^4*(k 9+k 10))
    (small : k 8*u 0 ≤ (k 9+k 10)*t)
    (pq : 0 < q) (pt : 0 < t)
    (gg : 2*P*g ≤ 1) (qg : q*coneTop P ≤ g)
    (ts : t*(7*coneTop P) ≤ 1)
    (os : 8*t*k 10*coneBase P ≤ q)
    (j1 : k 7 ≤ g*t) (j2 : 8*k 7 ≤ q)
    (slow : 4*(k 6+k 7+2*k 5*(u 4+v 3)) ≤ q) :
    ConeForces (coneWeights P) 0 t t m q (u-v) (vel k m E R u v) := by
  intro D pd y c bd
  rw [abs_mul,abs_of_pos pt] at y c
  have fl : k 7*|(u-v) 5| ≤ g*D := by
    have pg := pos_of_mul_pos_left ((hk 7).trans_le j1) pt.le
    linarith only [mul_le_mul_of_nonneg_right j1 (abs_nonneg ((u-v) 5)),
      mul_le_mul_of_nonneg_left c pg.le]
  have h : |(u-v) 7| ≤ coneBase P*D := bd 0
  have sz : t*size (u-v) ≤ D := by
    linarith only [mul_le_mul_of_nonneg_left (cone_size w.unit pd.le bd) pt.le,
      mul_le_mul_of_nonneg_right ts pd.le]
  refine ⟨?_,plane_c hk hs hu hv pt pd.le slow sz y c,?_⟩
  · have e : Cut.total (vel k m E R u v)+m*Cut.total (u-v) =
        k 7*(u-v) 5-k 10*(u-v) 7 := by
      simp [vel,velocity,envz_field,Cut.total]; ring
    rw [e,abs_mul,abs_of_pos pt]
    apply (mul_le_mul_of_nonneg_left (abs_sub _ _) pt.le).trans
    rw [abs_mul,abs_mul,abs_of_pos (hk 7),abs_of_pos (hk 10)]
    linarith only [mul_le_mul_of_nonneg_right j2 (mul_nonneg pt.le (abs_nonneg ((u-v) 5))),
      mul_le_mul_of_nonneg_left c pq.le,mul_le_mul_of_nonneg_right os pd.le,
      mul_le_mul_of_nonneg_left h (mul_pos pt (hk 10)).le]
  intro i eq
  have ne : i ≠ 4 := by
    rintro rfl
    change |0*(u-v) 5| = 1*D at eq
    rw [zero_mul,abs_zero,one_mul] at eq
    exact pd.ne eq
  have out : k 8*u 0*|Cut.total (u-v)| ≤ (k 9+k 10)*D := by
    linarith only [mul_le_mul_of_nonneg_right small (abs_nonneg (Cut.total (u-v))),
      mul_le_mul_of_nonneg_left y (add_pos (hk 9) (hk 10)).le]
  apply (cone_sensor hk w (hs.nonneg u hu 0) (hs.nonneg v hv 6) low pd.le out fl gg bd i ne eq).trans
  linarith only [mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (cone_weights w.unit i).2 pq.le).trans qg) pd.le]

#print axioms planar_forces
end
end GlobalEnvZ.Crossing.Net.SlowCore
