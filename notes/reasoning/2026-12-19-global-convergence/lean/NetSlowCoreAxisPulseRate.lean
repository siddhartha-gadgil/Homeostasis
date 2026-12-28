import NetSlowCoreAxisPulsePools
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



theorem pulse_rate (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (bx : ∀ z ∈ S, |mobile (z-v)| ≤ M) (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M)
    (hu : u ∈ S) :
    |netTransfer k u-netTransfer k v| ≤ pulseCost k m*M ∧
    |(k 7+m)*(u-v) 5| ≤ pulseCost k m*M ∧
    |velocity k m E R u 3| ≤ 2*(pulseCost k m*M) ∧
    |velocity k m E R u 4| ≤ 2*(pulseCost k m*M) ∧
    |velocity k m E R u 5| ≤ 2*(pulseCost k m*M) := by
  have inp (z) (hz : z ∈ S) := pulse_inputs hk hm hs hp tp bx bu hz
  have b (z) (hz : z ∈ S) := pulse_flux hk hs hp hz
    (fun i hi => (inp i hi).1) (fun i hi => (inp i hi).2)
  have c := pulse_complex hs hp hu b
  obtain ⟨p,r,j⟩ := pulse_rows hp u
  refine ⟨b u hu,c,?_⟩
  rw [p,r,j,two_mul]
  exact ⟨(abs_sub _ _).trans (add_le_add (inp u hu).1 (b u hu)),
    (abs_sub _ _).trans (add_le_add (inp u hu).2 (b u hu)),
    (abs_sub _ _).trans (add_le_add (b u hu) c)⟩

def pulseLimit (P : ℝ) := (P+P)*(1+2*P)+2*axisCeiling P

theorem pulse_limit (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (w : ExchangeWindow k P)
    (o : k 10 ≤ P) (sm : m ≤ axisCeiling P) : pulseCost k m ≤ pulseLimit P := by
  have p := zero_lt_one.trans_le w.unit
  have f := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have b : exchangeGain k m ≤ 2*P := by
    apply (div_le_iff₀ f).mpr
    linarith only [w.cd,mul_pos p (hk 4),mul_nonneg p.le hm]
  have n : 0 < exchangeGain k m := div_pos (mul_pos (by norm_num) (hk 2)) f
  exact add_le_add (mul_le_mul (add_le_add w.f o) (add_le_add (le_refl 1) b)
    (add_pos zero_lt_one n).le (by positivity)) (mul_le_mul_of_nonneg_left sm (by norm_num))

#print axioms pulse_rate
#print axioms pulse_limit

end
end GlobalEnvZ.Crossing.Net.SlowCore
