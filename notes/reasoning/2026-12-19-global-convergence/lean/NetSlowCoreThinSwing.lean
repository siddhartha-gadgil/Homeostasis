import NetSlowCoreThinReconstruct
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



def swingCost (P : ℝ) := (P^4+1)*spanCost P+P^4

theorem swing_pos (pp : 1 ≤ P) : 0 < swingCost P := by
  have h := zero_lt_one.trans_le pp
  unfold swingCost spanCost carry
  positivity

set_option maxHeartbeats 2000000 in
theorem thin_swing (hk : ∀ i, 0 < k i) (w : ExchangeWindow k P)
    (hs : Core k m E R S) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (low : k 8*v 6 ≤ P^4*(k 9+k 10))
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M) (hu : u ∈ S)
    (pd : 0 < d) (slow : speed k E R ≤ d)
    (cap : ∀ z ∈ S, mobile z ≤ d*Growth.Y k) :
    ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 → |six (z-v) i| ≤ swingCost P*(d*M) := by
  have pp := zero_lt_one.trans_le w.unit
  have h8 := hk 8
  have mn := (mag_pos _).trans (bd u hu)
  have dn := mul_nonneg pd.le mn
  have b := add_pos (hk 9) (hk 10)
  have sc : 0 < spanCost P := by unfold spanCost carry; positivity
  have fl (z) (hz : z ∈ S) := (c_peak hk hm hs hp tp bd hz).trans
    (mul_le_mul_of_nonneg_right slow mn)
  have out (z) (hz : z ∈ S) :
      k 8*z 0*|(z-v) 6| ≤ (k 9+k 10)*P^4*(d*M) := by
    have n := hs.nonneg z hz
    have c := cap z hz
    unfold mobile at c
    have l : z 0 ≤ d*Growth.Y k := by linarith only [c,n 1,n 2,n 7]
    have a : k 8*z 0 ≤ d*P^4*(k 9+k 10) := by
      linarith only [mul_le_mul_of_nonneg_left l h8.le,
        mul_le_mul_of_nonneg_left (setpoint_upper hk w) pd.le]
    linarith only [mul_le_mul a (mag_rows _ (bd z hz)).2.2.2.2 (abs_nonneg _) (by positivity)]
  obtain ⟨q,_,l,h,a,c,f⟩ := cumulative_peaks hk hm hs hp hu fl out
  obtain ⟨x,y,z⟩ := cumulative_delay hk w q a c f dn
  have bound : q 0 ≤ P^4*spanCost P*(d*M)+P^4*(d*M) := by
    apply le_of_mul_le_mul_left _ b
    linarith only [h,mul_le_mul_of_nonneg_left x (mul_pos h8 (hp.1 6)).le,
      mul_le_mul_of_nonneg_right low (mul_nonneg sc.le dn)]
  intro i hi j hj
  apply (l i hi j).trans
  unfold swingCost
  fin_cases j <;> first | contradiction | linarith! only [bound,x,y,z,mul_nonneg sc.le dn]

#print axioms thin_swing

end
end GlobalEnvZ.Crossing.Net.SlowCore
