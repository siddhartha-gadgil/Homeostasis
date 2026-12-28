import NetSlowCoreAbundantReserve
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



variable {δ : ℝ}

set_option maxHeartbeats 1200000 in
theorem reserve_donor (hk : ∀ i, 0 < k i) (hr : 0 < R) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (bx : ∀ z ∈ S, |mobile (z-v)| ≤ M)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M) (hu : u ∈ S)
    (pd : 0 < δ) (ld : δ ≤ 1) (res : δ*R ≤ u 4) (eqres : δ*R ≤ v 4) :
    δ^2*(|(u-v) 3|+|(u-v) 5|) ≤
      transferLag k R*(δ*pulseCost k m+2*k 4*E/R)*M := by
  have c := (pool_transfer hk hm hs hp tp bx bu hu).1
  have mn := (abs_nonneg _).trans c
  have r : |(u-v) 4| ≤ 2*M := by
    have ru : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
    have rv : v 4+v 5+v 6+v 7 = R := congrFun tp 1
    have t := bu u hu
    rw [abs_le] at c t ⊢
    simp only [Cut.total,Pi.sub_apply] at c t ⊢
    constructor <;> linarith only [ru,rv,c,t]
  obtain ⟨net,d,_⟩ := pulse_rate hk hm hs hp tp bx bu hu
  rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg (hk 7) hm)] at d
  have j : k 7*|(u-v) 5| ≤ pulseCost k m*M := by
    linarith only [d,mul_nonneg hm (abs_nonneg ((u-v) 5))]
  have f := fast_donor hk hr net j
  have err := reserve_error (v := v) hr (hs.totals u hu) (hs.nonneg u hu) res (hp.1 3).le
  have l : δ*(|(u-v) 3|+|(u-v) 5|) ≤ transferLag k R*(pulseCost k m*M)+v 3/R*(2*M) := by
    linarith only [err,f,mul_le_mul_of_nonneg_right ld (abs_nonneg ((u-v) 5)),
      mul_le_mul_of_nonneg_left r (div_nonneg (hp.1 3).le hr.le)]
  have steady := reserve_steady hk hr hm hp tp eqres ld
  have p : δ*v 3 ≤ transferLag k R*k 4*E := by
    linarith only [steady,mul_pos pd (hp.1 5)]
  have b := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right p hr.le) mn
  simp only [div_eq_mul_inv] at b l ⊢
  linarith only [b,mul_le_mul_of_nonneg_left l pd.le]

#print axioms reserve_donor
end
end GlobalEnvZ.Crossing.Net.SlowCore
