import NetSlowCoreAbundantInventory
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



theorem split_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hr : 0 < R)
    (win : ExchangeWindow k P) (d : driftWindow k m P)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (res : R/2 ≤ v 4) (lag : transferLag k R ≤ L)
    (large : inventoryLimit P L*((1+P*q)*q) < k 8*E) :
    q < k 8*(v 0+v 6) := by
  by_contra! low
  have pp := zero_lt_one.trans_le win.unit
  have b := hk 5
  have i := hk 6
  have j := hk 7
  have pl : 0 < L := lt_of_lt_of_le (by unfold transferLag; positivity) lag
  have n := hp.1
  have pa := mul_pos (hk 8) (n 0)
  have py := mul_pos (hk 8) (n 6)
  have a : k 8*v 0 ≤ q := by linarith only [low,py]
  have y : k 8*v 6 ≤ q := by linarith only [low,pa]
  have h : v 7 ≤ P*q*v 0 := by
    have r := hp.2 7
    simp [envz_field] at r
    have f : k 10*v 7 ≤ q*v 0 := by
      linarith only [r,mul_le_mul_of_nonneg_right y (n 0).le,mul_pos (hk 9) (n 7),
        mul_nonneg hm (n 7).le]
    linarith only [mul_le_mul_of_nonneg_left f pp.le,mul_le_mul_of_nonneg_right win.oi (n 7).le]
  have s : k 8*(v 0+v 7) ≤ (1+P*q)*q := by
    have pq := pa.trans_le a
    linarith only [mul_le_mul_of_nonneg_left h (hk 8).le,
      mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 1+P*q)]
  have t := steady_inventory hk hm hr win d hp tp res lag
  have pn : 0 ≤ inventoryLimit P L := by unfold inventoryLimit; positivity
  linarith only [large,mul_le_mul_of_nonneg_left s pn,mul_le_mul_of_nonneg_left t (hk 8).le]

#print axioms split_scale
end
end GlobalEnvZ.Crossing.Net.SlowCore
