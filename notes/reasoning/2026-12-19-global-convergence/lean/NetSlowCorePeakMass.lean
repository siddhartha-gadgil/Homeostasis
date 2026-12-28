import NetSlowCorePeakStock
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


theorem stock_mag (nu : ∀ i, 0 ≤ u i) (nv : ∀ i, 0 ≤ v i) :
    mag5 (u-v) ≤ stock u+stock v := by
  have a (i) : |(u-v) i| ≤ u i+v i := by
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (nu i),abs_of_nonneg (nv i)])
  unfold mag5 size stock mobile
  linarith only [a 0,a 1,a 2,a 7,a 6]

theorem peak_mass (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (big : 1 ≤ k 8*inflow k m E v) (slow : stockSlope k*speed k E R ≤ 1/2)
    (hu : u ∈ S) : mag5 (u-v) ≤ 4*stockSlope k*inflow k m E v := by
  have nv (i) := (hp.1 i).le
  have hv : v ∈ pool E R := ⟨nv,tp⟩
  have sn : 0 ≤ stock v := by unfold stock mobile; linarith only [nv 0,nv 1,nv 2,nv 6,nv 7]
  have hw' : m = 0 → ∀ z ∈ insert v S, 0 < Critical.W k z := by
    intro e z hz
    rcases hz with rfl|hz
    · obtain ⟨_,ht,_,_⟩ := Critical.coeff hk
      exact lt_of_lt_of_le (by linarith only [hp.1 0,nv 1,nv 4,nv 5,nv 7,mul_nonneg ht.le (nv 2)]) (Critical.lower hk _ nv).2
    exact hw e z hz
  have f (z) (hz : z ∈ insert v S) := (stock_bound hk he hm hr le_rfl hv
    (funext hp.2) (core_with hs hp tp) hw' hz).trans
      (stock_slope hk he hm hv (speed_pos hk he hr).le big)
  linarith only [stock_mag (hs.nonneg u hu) nv,f v (mem_insert _ _),
    f u (mem_insert_of_mem v hu),mul_le_mul_of_nonneg_right slow sn]

#print axioms peak_mass

end
end GlobalEnvZ.Crossing.Net.SlowCore
