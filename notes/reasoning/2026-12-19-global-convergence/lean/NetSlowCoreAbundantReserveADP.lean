import NetSlowCoreAbundantSystem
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



def adpFactor (P L : ℝ) := inventoryLimit P L*(2*(1+P^4))

set_option maxHeartbeats 1800000 in
theorem adp_reserve (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hr : 0 < R)
    (win : ExchangeWindow k P) (d : driftWindow k m P)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (res : R/2 ≤ v 4) (lag : transferLag k R ≤ L) (small : m*P^4 ≤ 1/2) :
    E ≤ adpFactor P L*v 0 := by
  have pp := zero_lt_one.trans_le win.unit
  have b := hk 5
  have i := hk 6
  have j := hk 7
  have pl : 0 < L := lt_of_lt_of_le (by unfold transferLag; positivity) lag
  have n := hp.1
  obtain ⟨_,r,g,t⟩ := transfer_bypass k m E R v
  rw [show velocity k m E R v = 0 from funext hp.2] at r g t
  simp only [Cut.total,donorPool,Pi.zero_apply,zero_add] at r g t
  have z : v 1 ≤ P*(v 0+m*(v 0+v 7)) := by
    apply le_of_mul_le_mul_left _ (hk 1)
    linarith only [g,mul_le_mul_of_nonneg_right win.ab (n 0).le,
      mul_le_mul_of_nonneg_right win.b (mul_nonneg hm (add_pos (n 0) (n 7)).le)]
  have atp : v 2 ≤ P*v 1 := by
    apply le_of_mul_le_mul_left _ (hk 3)
    linarith only [t,mul_le_mul_of_nonneg_right win.cd (n 1).le,
      mul_nonneg hm (n 2).le,mul_pos (hk 4) (n 2)]
  have h : v 7 ≤ P^2*v 2 := by
    have a : k 10*v 7 ≤ P*v 2 := by
      linarith only [r,mul_le_mul_of_nonneg_right win.f (n 2).le,
        mul_nonneg hm (add_pos (add_pos (n 6) (n 7)) (add_pos (n 3) (n 5))).le]
    linarith only [mul_le_mul_of_nonneg_left a pp.le,mul_le_mul_of_nonneg_right win.oi (n 7).le]
  have q : v 0+v 7 ≤ 2*(1+P^4)*v 0 := by
    linarith only [h,mul_le_mul_of_nonneg_left atp (sq_nonneg P),
      mul_le_mul_of_nonneg_left z (pow_pos pp 3).le,
      mul_le_mul_of_nonneg_right small (add_pos (n 0) (n 7)).le]
  unfold adpFactor
  rw [mul_assoc]
  exact (steady_inventory hk hm hr win d hp tp res lag).trans
    (mul_le_mul_of_nonneg_left q (by unfold inventoryLimit; positivity))

#print axioms adp_reserve
end
end GlobalEnvZ.Crossing.Net.SlowCore
