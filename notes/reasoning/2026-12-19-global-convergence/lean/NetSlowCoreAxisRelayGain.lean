import NetSlowCoreAxisRelayPeak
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



set_option maxHeartbeats 2000000 in
theorem relay_damped (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H) :
    (1+m/k 4)*|Cut.total (u-v)-mobile (u-v)| ≤ U+(1+k 10*(delayZ k+delayT k))*H := by
  obtain ⟨t,z,a,bt,et,ez,ea⟩ := relay_peak hk hm hs hp hu bu bh
  apply (mul_le_mul_of_nonneg_left bt (by have := hk 4; positivity : 0 ≤ 1+m/k 4)).trans
  have A := hk 0
  have B := hk 1
  have C := hk 2
  have D := hk 3
  have F := hk 4
  have s := add_pos D F
  unfold delayT delayZ delayA
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    (1/k 4)*et + ((k 3+k 4)/(k 2*k 4))*ez + (k 1*(k 3+k 4)/(k 0*k 2*k 4))*ea

#print axioms relay_damped

set_option maxHeartbeats 2000000 in
theorem relay_gain (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H) :
    |Cut.total (u-v)-mobile (u-v)| ≤ U+(1+k 10*(delayZ k+delayT k))*H := by
  have f := hk 4
  exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right
    (div_nonneg hm f.le))) (relay_damped hk hm hs hp hu bu bh)

#print axioms relay_gain

end
end GlobalEnvZ.Crossing.Net.SlowCore
