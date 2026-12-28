import NetSlowCoreAxisSupplyGain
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



theorem supply_output (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) (hu : u ∈ S)
    (bh : ∀ z ∈ S, |(z-v) 7| ≤ H) :
    m*|Cut.total (u-v)| ≤ (k 10+supplyRate k m)*H := by
  obtain ⟨z,hz,e,b⟩ := six_coordinate hs hp hu 4
  let M := |Cut.total (z-v)|
  have bu (i) (hi : i ∈ S) : |Cut.total (i-v)| ≤ M := b i hi
  apply (mul_le_mul_of_nonneg_left (bu u hu) hm).trans
  by_contra! bad
  have gain (i) (hi : i ∈ S) : |Cut.total (i-v)-mobile (i-v)| ≤ M+0*H := by
    rw [zero_mul,add_zero]
    exact supply_gain hk hm hs hp hi bu bh bad.le
  obtain ⟨r,hr,h⟩ := relay_loop hk hm hs hp tp hz bu bh gain rfl e
  have mn : 0 ≤ M := abs_nonneg _
  have n := (abs_nonneg _).trans (bh z hz)
  have p := mul_pos (hk 5) (hp.1 3)
  have l := add_pos_of_pos_of_nonneg (add_pos (add_pos_of_pos_of_nonneg (hk 6) hm) p)
      (mul_nonneg (hk 5).le hr.1)
  have q : 0 < supplyRate k m := by
    have := hk 2
    have := hk 3
    have := hk 4
    unfold supplyRate
    positivity
  have d : k 10*H < m*M := by linarith only [bad,mul_nonneg q.le n]
  dsimp only at h
  linarith only [h,mul_lt_mul_of_pos_left d l,mul_lt_mul_of_pos_left d (hk 7),
    mul_nonneg (mul_pos (hk 7) p).le mn]

#print axioms supply_output

end
end GlobalEnvZ.Crossing.Net.SlowCore
