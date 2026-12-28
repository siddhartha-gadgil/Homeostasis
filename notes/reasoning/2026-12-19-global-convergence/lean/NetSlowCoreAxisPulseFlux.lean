import NetSlowCoreAxisPulseRows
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



theorem pulse_complex (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bd : ∀ z ∈ S, |netTransfer k z-netTransfer k v| ≤ L) :
    |(k 7+m)*(u-v) 5| ≤ L := by
  obtain ⟨z,hz,h,e⟩ := row_single hs (funext hp.2) hu 5
  have r := (pulse_rows hp z).2.2
  rw [vel,show velocity k m E R v = 0 from funext hp.2,sub_zero] at e
  have q := bd z hz
  rw [show netTransfer k z-netTransfer k v = (k 7+m)*(z-v) 5 by linarith only [r,e],
    abs_mul] at q
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans q

set_option maxHeartbeats 2000000 in
theorem pulse_flux (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bt : ∀ z ∈ S, |k 4*(z-v) 2-m*(z-v) 3| ≤ L)
    (bh : ∀ z ∈ S, |k 10*(z-v) 7-m*(z-v) 4| ≤ L) :
    |netTransfer k u-netTransfer k v| ≤ L := by
  obtain ⟨z,hz,mx,e⟩ := pulse_peak hs hu v
  apply (mx u hu).trans
  by_contra! bad
  let c := sg (netTransfer k z-netTransfer k v)
  have hit : c*(netTransfer k z-netTransfer k v) = _ := AllCapture.hit _
  have r := pulse_rows hp z
  have p : c*velocity k m E R z 3 < 0 := by
    have a : c*(k 4*(z-v) 2-m*(z-v) 3) ≤ L := (AllCapture.under _ _).trans (bt z hz)
    rw [r.1]
    linarith only [hit,bad,a]
  have q : c*velocity k m E R z 4 < 0 := by
    have a : c*(k 10*(z-v) 7-m*(z-v) 4) ≤ L := (AllCapture.under _ _).trans (bh z hz)
    rw [r.2.1]
    linarith only [hit,bad,a]
  have g : 0 ≤ c*velocity k m E R z 5 := by
    have a : c*((k 7+m)*(z-v) 5) ≤ |netTransfer k z-netTransfer k v| :=
      (AllCapture.under _ _).trans (pulse_complex hs hp hz mx)
    rw [r.2.2]
    linarith only [hit,a]
  have n := hs.nonneg z hz
  have h : 0 < z 3 := by
    by_contra! h
    obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
    have loc : IsLocalMin (fun t => x t 3) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hx]
      exact h.trans (hs.nonneg _ (mem t) 3)
    have eq := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dx 0) 3)
    rw [hx] at eq
    rw [eq,mul_zero] at p
    exact lt_irrefl _ p
  linarith only [congrArg (fun x => c*x) e,mul_neg_of_pos_of_neg (mul_pos (hk 5) h) q,
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hk 5).le (n 4)) p.le,
    mul_nonneg (hk 6).le g]

#print axioms pulse_complex
#print axioms pulse_flux

end
end GlobalEnvZ.Crossing.Net.SlowCore
