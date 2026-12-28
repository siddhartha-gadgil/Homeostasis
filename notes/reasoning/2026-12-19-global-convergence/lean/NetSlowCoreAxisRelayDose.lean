import NetSlowCoreAxisRelayGlobal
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



theorem relay_supply (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R]) :
    m*v 6 ≤ k 4*E := by
  have h := hp.2 7
  have i := hp.2 3
  have j := hp.2 5
  have y := hp.2 6
  simp [envz_field] at h i j y
  have n := hp.1
  have e : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun tp 0
  have t : v 2 ≤ E := by linarith only [e,n 0,n 1,n 3,n 5,n 7]
  linarith only [h,i,j,y,mul_le_mul_of_nonneg_left t (hk 4).le,
    mul_pos (hk 10) (n 7),mul_pos hm (n 3),mul_pos hm (n 5),mul_pos hm (n 7)]

theorem relay_margin (hk : ∀ i, 0 < k i) (hm : 0 < m) (hp : 0 < p)
    (hr : 0 ≤ r) (ha : 0 < a) (small : (k 10+k 7*relayCost k)*a < m) :
    0 < relayMargin k m p a r := by
  have c : 0 < relayCost k := by
    have := hk 0
    have := hk 1
    have := hk 2
    have := hk 3
    have := hk 4
    have := hk 10
    unfold relayCost delayT delayZ delayA
    positivity
  have j := hk 7
  have g := mul_nonneg (hk 5).le hr
  have v := mul_pos (hk 5) hp
  have f : k 10*a < m := by linarith only [small,mul_pos (mul_pos j c) ha]
  unfold relayMargin
  dsimp only
  linarith only [mul_lt_mul_of_pos_left f (add_pos (add_pos (hk 6) hm) v),
    mul_lt_mul_of_pos_left f j,mul_le_mul_of_nonneg_left small.le g,mul_pos j v]

#print axioms relay_supply
#print axioms relay_margin

end
end GlobalEnvZ.Crossing.Net.SlowCore
