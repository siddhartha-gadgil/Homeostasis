import NetSlowCoreAxisRelayFailure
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



def supplyRate (k : Nine.Rates) (m : ℝ) := k 2*k 4/(k 3+k 4+k 2+m)

set_option maxHeartbeats 2400000 in
theorem supply_gain (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H)
    (fast : (k 10+supplyRate k m)*H ≤ m*U) :
    |Cut.total (u-v)-mobile (u-v)| ≤ U := by
  obtain ⟨t,z,a,_,_,bt,et,ez,ea⟩ := relay_losses hk hs hp hu bu bh
  apply bt.trans
  by_contra! bad
  have A := hk 0
  have B := hk 1
  have C := hk 2
  have D := hk 3
  have F := hk 4
  have s := add_pos D F
  have n := (abs_nonneg _).trans (bh u hu)
  let q := supplyRate k m
  let l := k 2*k 4/(k 3+k 4)
  have pl : 0 < l := by unfold l; positivity
  have pq : 0 < q := by unfold q supplyRate; positivity
  have tz : q*H ≤ (k 3+k 4)*(z-t) := by
    change (k 10+q)*H ≤ _ at fast
    linarith only [fast,et,mul_le_mul_of_nonneg_left bad.le hm]
  have zt := le_of_sub_nonneg (nonneg_of_mul_nonneg_right ((mul_nonneg pq.le n).trans tz) s)
  have ou : k 10*H ≤ m*U := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right pq.le) n).trans fast
  have az : k 1*(a-z) ≤ l*H := by
    rcases le_total a z with e|e
    · exact (mul_nonpos_of_nonneg_of_nonpos B.le (sub_nonpos.mpr e)).trans (mul_nonneg pl.le n)
    apply le_of_mul_le_mul_left _ A
    have ma := mul_le_mul_of_nonneg_left (bad.le.trans (zt.trans e)) hm
    have id : k 1*(k 0*l/k 1) = k 0*l := mul_div_cancel₀ _ B.ne'
    change _ ≤ (k 10+k 0*l/k 1)*H at ea
    linarith only [mul_le_mul_of_nonneg_left ea B.le,
      mul_le_mul_of_nonneg_left (ou.trans ma) B.le,congrArg (fun x => x*H) id]
  have mix : l+k 2*k 3/(k 3+k 4) = k 2 := by unfold l; field_simp; ring
  have jump : (k 2+m)*(z-t)+q*H < l*H := by
    change l*(z-U)+_ ≤ _ at ez
    change (k 10+q)*H ≤ _ at fast
    linarith only [ez,az,fast,congrArg (fun x => x*(z-t)) mix,
      mul_lt_mul_of_pos_left bad pl,mul_le_mul_of_nonneg_left bad.le hm]
  have id : (k 3+k 4+k 2+m)*q = (k 3+k 4)*l := by
    unfold q supplyRate l
    rw [mul_div_cancel₀ _ (by positivity),mul_div_cancel₀ _ s.ne']
  linarith only [mul_lt_mul_of_pos_left jump s,
    mul_le_mul_of_nonneg_left tz (add_nonneg C.le hm),congrArg (fun x => x*H) id]

#print axioms supply_gain

end
end GlobalEnvZ.Crossing.Net.SlowCore
