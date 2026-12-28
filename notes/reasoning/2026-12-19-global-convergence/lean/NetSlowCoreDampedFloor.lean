import NetSlowCoreDampedRow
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


set_option maxHeartbeats 1600000 in
theorem damped_floor (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (pm : 0 < M) (pe : 0 < ε)
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M)
    (big : 4*(speed k E R+k 9+k 8*v 6) ≤ ε*(k 8*v 0))
    (hu : u ∈ S) : -(ε/2) ≤ (u-v) 6/M := by
  have h8 := hk 8
  have h9 := hk 9
  have py := mul_pos h8 (hp.1 6)
  have sp : 0 ≤ speed k E R := by
    have h := c_peak hk hm hs hp tp bd hu
    exact nonneg_of_mul_nonneg_left ((mul_nonneg (hk 7).le (abs_nonneg _)).trans h) pm
  apply (le_div_iff₀ pm).mpr
  rcases le_total (v 0) (2*M) with l|l
  · apply le_of_mul_le_mul_left _ h8
    simp only [Pi.sub_apply]
    linarith only [big,sp,h9,mul_nonneg h8.le (hs.nonneg u hu 6),
      mul_le_mul_of_nonneg_left l (mul_pos pe h8).le]
  obtain ⟨z,hz,mx,e⟩ := row_single hs (funext hp.2) hu 6
  obtain ⟨a,_,_,h,_⟩ := mag_rows _ (bd z hz)
  have low : v 0 ≤ 2*z 0 := by
    simp only [Pi.sub_apply] at a
    linarith only [l,(abs_le.mp a).1]
  have eq : (k 8*z 0+m)*(z-v) 6 = k 7*(z-v) 5+k 9*(z-v) 7-k 8*v 6*(z-v) 0 := by
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply]
    linarith only [e]
  have q := add_nonneg (mul_nonneg h8.le (hs.nonneg z hz 0)) hm
  have flux := c_peak hk hm hs hp tp bd hz
  have lim : (k 8*z 0+m)*|(z-v) 6| ≤ (speed k E R+k 9+k 8*v 6)*M := by
    rw [← abs_of_nonneg q,← abs_mul,eq]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    rw [abs_mul,abs_of_pos (hk 7),abs_mul,abs_of_pos h9,abs_mul,abs_of_pos py]
    linarith only [flux,mul_le_mul_of_nonneg_left h h9.le,mul_le_mul_of_nonneg_left a py.le]
  have bound : |(z-v) 6| ≤ ε/2*M := by
    apply le_of_mul_le_mul_left _ (mul_pos h8 (hp.1 0))
    linarith only [lim,mul_le_mul_of_nonneg_right big pm.le,
      mul_le_mul_of_nonneg_right low (mul_nonneg h8.le (abs_nonneg ((z-v) 6))),
      mul_nonneg hm (abs_nonneg ((z-v) 6))]
  linarith only [(abs_le.mp (mx.trans bound)).1]

#print axioms damped_floor

end
end GlobalEnvZ.Crossing.Net.SlowCore
