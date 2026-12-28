import NetSlowCoreSwing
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

theorem tilt_shift (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β)
    (one : β ≤ 1) (pl : 0 ≤ β*k 8*T) (lim : β*k 8*T ≤ H) (a p : Species) :
    |(tilt k b g d β T a-tilt k b g d β T p)-(a 6-p 6)| ≤
      (1+H*(b+g+d))*size (a-p) := by
  rw [show (tilt k b g d β T a-tilt k b g d β T p)-(a 6-p 6) =
      (1-β)*(a 7-p 7)-β*k 8*T*(lag b g d a-lag b g d p) by unfold tilt Cut.total; ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr one),abs_of_nonneg pl]
  linarith only [mul_le_mul (show 1-β ≤ 1 by linarith only [pβ]) (paired a p).2
    (abs_nonneg _) zero_le_one,
    mul_le_mul lim (lag_change pb pg pd a p) (abs_nonneg _) (pl.trans lim)]

set_option maxHeartbeats 1000000 in
theorem tilt_gap (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hu : u ∈ S) (hv : v ∈ S) (pos : 0 < M) (gap : 3*M/4 ≤ u 6-v 6)
    (bound : ∀ x ∈ S, ∀ y ∈ S, mag5 (x-y) ≤ M)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β) (one : β ≤ 1)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (out : ∀ z ∈ S, k 8*z 6 ≤ H)
    (small : ∀ x ∈ S, ∀ y ∈ S, (1+H*(b+g+d))*size (x-y) ≤ M/8)
    (strong : ∀ z ∈ S, 4*(1+H*(b+g))*k 7 < m+β*k 8*z 0) : False := by
  let t := (u 6+v 6)/2
  have pt : 0 ≤ t := div_nonneg (add_nonneg (hs.nonneg u hu 6) (hs.nonneg v hv 6)) (by norm_num)
  have pl : 0 ≤ β*k 8*t := mul_nonneg (mul_pos pβ (hk 8)).le pt
  have lim : β*k 8*t ≤ H := by
    have e : k 8*t ≤ H := by unfold t; linarith only [out u hu,out v hv]
    linarith only [e,mul_le_mul_of_nonneg_right one (mul_nonneg (hk 8).le pt)]
  let w := tilt k b g d β t
  have cw : Continuous w := by unfold w tilt Cut.total lag read; fun_prop
  obtain ⟨a,ha,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ cw.continuousOn
  obtain ⟨p,hp,mn⟩ := hs.compact.exists_isMinOn ⟨v,hv⟩ cw.continuousOn
  have h (i) (hi : i ∈ S) (j) (hj : j ∈ S) : w i-w j-(i 6-j 6) ≤ M/8 :=
    (le_abs_self _).trans ((tilt_shift pb pg pd pβ one pl lim i j).trans (small i hi j hj))
  have ax : w u ≤ w a := mx hu
  have px : w p ≤ w v := mn hv
  have x : M/4 ≤ a 6-t := by unfold t; linarith only [gap,h a ha u hu,ax]
  have y : M/4 ≤ t-p 6 := by unfold t; linarith only [gap,h v hv p hp,px]
  have l : M/4 ≤ w a-w p := by linarith only [gap,h v hv u hu,ax,px,pos]
  have ca : |a 5-p 5| ≤ M := pair_peak hk hm hs ha hp bound
  have co : |1-β*k 8*t*(b+g)| ≤ 1+H*(b+g) := by
    have n := mul_nonneg pl (add_pos pb pg).le
    have e := mul_le_mul_of_nonneg_right lim (add_pos pb pg).le
    apply abs_le.mpr
    constructor <;> linarith only [n,e]
  have j : (1-β*k 8*t*(b+g))*(a 5-p 5) ≤ (1+H*(b+g))*M := (le_abs_self ((1-β*k 8*t*(b+g))*(a 5-p 5))).trans
    (by rw [abs_mul]; exact mul_le_mul co ca (abs_nonneg _) ((abs_nonneg _).trans co))
  have da := tilt_zero hs ha (Or.inr mx) hd hg hb be
  have dp := tilt_zero hs hp (Or.inl mn) hd hg hb be
  have mL := mul_le_mul_of_nonneg_left l hm
  unfold w at mL
  linarith only [da,dp,mL,mul_le_mul_of_nonneg_left j (hk 7).le,
    mul_le_mul_of_nonneg_left x (mul_nonneg (mul_pos pβ (hk 8)).le (hs.nonneg a ha 0)),
    mul_nonneg (mul_nonneg (mul_pos pβ (hk 8)).le (hs.nonneg p hp 0))
      ((by positivity : 0 ≤ M/4).trans y),
    mul_lt_mul_of_pos_right (strong a ha) pos]

#print axioms tilt_gap
end
end GlobalEnvZ.Crossing.Net.SlowCore
