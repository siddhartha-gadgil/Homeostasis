import NetSlowCoreProductPeak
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

def linearCost (k : Nine.Rates) (m : ℝ) := k 0+m+k 1+k 9+k 10+1

theorem mag_rows (z : Species) (bd : mag5 z ≤ M) :
    |z 0| ≤ M ∧ |z 1| ≤ M ∧ |z 2| ≤ M ∧ |z 7| ≤ M ∧ |z 6| ≤ M := by
  unfold mag5 size at bd
  have a := abs_nonneg (z 0)
  have b := abs_nonneg (z 1)
  have c := abs_nonneg (z 2)
  have d := abs_nonneg (z 7)
  have e := abs_nonneg (z 6)
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 1200000 in
theorem product_range (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (bound : ∀ z ∈ S, mag5 (z-v) ≤ M) (small : speed k E R ≤ 1)
    (hu : u ∈ S) : |prodGap k u v| ≤ linearCost k m*M := by
  apply product_peak hs hu
  intro z hz
  have h0 := hk 0
  have h1 := hk 1
  have h9 := hk 9
  have h10 := hk 10
  let w := z-v
  have a : velocity k m E R z 0+prodGap k z v =
      -(k 0+m)*w 0+k 1*w 1+(k 9+k 10)*w 7 := by
    have r := hp.2 0
    simp [velocity,envz_field,prodGap,w] at r ⊢
    linarith only [r]
  have b : velocity k m E R z 6+prodGap k z v =
      k 7*w 5+k 9*w 7-m*w 6 := by
    have r := hp.2 6
    simp [velocity,envz_field,prodGap,w] at r ⊢
    linarith only [r]
  have mn := (mag_pos _).trans (bound z hz)
  have f : k 7*|w 5| ≤ M := (c_peak hk hm hs hp tp bound hz).trans
    (by simpa using mul_le_mul_of_nonneg_right small mn)
  obtain ⟨a0,a1,_,a7,a6⟩ := mag_rows w (bound z hz)
  rw [a,b]
  unfold linearCost
  constructor
  · apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
    rw [abs_mul,abs_mul (k 1),abs_mul (k 9+k 10),abs_neg,
      abs_of_pos (add_pos_of_pos_of_nonneg h0 hm),abs_of_pos h1,abs_of_pos (add_pos h9 h10)]
    linarith only [mn,mul_le_mul_of_nonneg_left a0 (add_nonneg h0.le hm),
      mul_le_mul_of_nonneg_left a1 h1.le,mul_le_mul_of_nonneg_left a7 (add_pos h9 h10).le]
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
  rw [abs_mul,abs_mul (k 9),abs_mul m,abs_of_pos (hk 7),abs_of_pos h9,abs_of_nonneg hm]
  linarith only [f,mul_le_mul_of_nonneg_left a7 h9.le,mul_le_mul_of_nonneg_left a6 hm,
    mul_nonneg (add_pos (add_pos h0 h1) h10).le mn]

#print axioms product_range

end
end GlobalEnvZ.Crossing.Net.SlowCore
