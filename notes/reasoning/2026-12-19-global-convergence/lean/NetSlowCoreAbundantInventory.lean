import NetSlowCoreAbundantTransit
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



def inventoryLimit (P L : ℝ) := 1+(1+(1+2*L*P)*P)*(2*P^2)

set_option maxHeartbeats 1800000 in
theorem steady_inventory (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hr : 0 < R)
    (win : ExchangeWindow k P) (d : driftWindow k m P)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (res : R/2 ≤ v 4) (lag : transferLag k R ≤ L) :
    E ≤ inventoryLimit P L*(v 0+v 7) := by
  have pp := zero_lt_one.trans_le win.unit
  have b := hk 5
  have i := hk 6
  have j := hk 7
  have pl : 0 < L := lt_of_lt_of_le (by unfold transferLag; positivity) lag
  have n := hp.1
  have p := add_pos (n 0) (n 7)
  obtain ⟨_,_,e,t⟩ := transfer_bypass k m E R v
  rw [show velocity k m E R v = 0 from funext hp.2] at e t
  simp only [Pi.zero_apply,zero_add] at e t
  have z : v 1 ≤ 2*P^2*(v 0+v 7) := by
    have h : k 1*v 1 ≤ 2*P*(v 0+v 7) := by
      linarith only [e,mul_le_mul_of_nonneg_right d.2.1 (n 0).le,
        mul_le_mul_of_nonneg_right d.1 p.le,mul_pos pp (n 7)]
    linarith only [mul_le_mul_of_nonneg_left h pp.le,mul_le_mul_of_nonneg_right win.b (n 1).le]
  have atp : v 2 ≤ P*v 1 := by
    apply le_of_mul_le_mul_left _ (hk 3)
    linarith only [t,mul_le_mul_of_nonneg_right win.cd (n 1).le,
      mul_nonneg hm (n 2).le,mul_pos (hk 4) (n 2)]
  have f : v 3+v 5 ≤ 2*L*P*v 2 := by
    apply (steady_transit hk hm hr hp res).trans
    rw [← mul_assoc]
    have pt : 0 < transferLag k R := by unfold transferLag; positivity
    have h := mul_le_mul lag win.f (hk 4).le pl.le
    linarith only [mul_le_mul_of_nonneg_right h (n 2).le]
  have total : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  unfold inventoryLimit
  linarith only [total,f,mul_le_mul_of_nonneg_left atp (by positivity : 0 ≤ 1+2*L*P),
    mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 1+(1+2*L*P)*P)]

#print axioms steady_inventory
end
end GlobalEnvZ.Crossing.Net.SlowCore
