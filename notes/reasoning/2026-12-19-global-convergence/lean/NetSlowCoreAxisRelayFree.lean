import NetSlowCoreAxisRelaySensor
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
theorem relay_free (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (small : k 8*(E+v 6*axisCost P) ≤ a*(k 9+k 10+m)) (ha : a < 1)
    (out : k 10*a < m) (feed : k 4*relayCost k*a ≤ m) : Cut.ClassGlobal k m E R := by
  apply Cut.class_global hk he hr hm.le (fun e => (hm.ne' e).elim)
  intro S hs _
  have gain (M : ℝ) (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ M)
      (bh : ∀ z ∈ S, |(z-v) 7| ≤ a*M) (z) (hz : z ∈ S) :
      |Cut.total (z-v)-mobile (z-v)| ≤ M+0*(a*M) := by
    rw [zero_mul,add_zero]
    have mn := (abs_nonneg _).trans (bu z hz)
    have f := hk 4
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+m/k 4)
    apply (relay_damped hk hm.le hs hp hz bu bh).trans
    have d : relayCost k*a ≤ m/k 4 := by
      rw [le_div_iff₀ f]
      linarith only [feed]
    unfold relayCost at d
    linarith only [mul_le_mul_of_nonneg_right d mn]
  have test (r : ℝ) (h : r ∈ Set.Icc (0 : ℝ) R) :
      let l := k 6+m+k 5*v 3+k 5*r
      (l*k 10+k 7*(k 5*r*0+k 10))*a < l*m+k 7*(m+k 5*v 3) := by
    have p := mul_pos (hk 5) (hp.1 3)
    have l := add_pos_of_pos_of_nonneg (add_pos (add_pos (hk 6) hm) p)
      (mul_nonneg (hk 5).le h.1)
    dsimp only
    linarith only [mul_lt_mul_of_pos_left out l,mul_lt_mul_of_pos_left out (hk 7),mul_pos (hk 7) p]
  have eq (u) (hu : u ∈ S) := relay_core hk hm.le hs hp tp w o small ha gain test hu
  exact fun u hu z hz => (eq u hu).trans (eq z hz).symm

#print axioms relay_free

end
end GlobalEnvZ.Crossing.Net.SlowCore
