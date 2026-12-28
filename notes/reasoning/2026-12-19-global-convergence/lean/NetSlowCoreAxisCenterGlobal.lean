import NetSlowCoreAxisCenterTest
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


open Critical.Copy Critical.Copy.Center
variable {θ : ℝ}

theorem center_collapse (hk : ∀ i, 0 < k i) (hm : 0 < m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (cap : ∀ z ∈ S, z 0 ≤ Q)
    (small : centerGain k m*Q*Growth.Y k < m*(Growth.Y k-v 6)) : S.Subsingleton := by
  intro u hu z hz
  let θ := v 6/Growth.Y k
  have py := Growth.Y_pos hk
  have e : v 6 = θ*Growth.Y k := (div_mul_cancel₀ _ py.ne').symm
  have sm : centerGain k m*Q < (1-θ)*m := by
    apply lt_of_mul_lt_mul_right _ py.le
    rw [e] at small
    linarith only [small]
  obtain ⟨t,B,h,c⟩ := center_test hk hm ((hs.nonneg u hu 0).trans (cap u hu))
    (div_pos (hp.1 6) py).le sm
  have eq := center_core hk hm.le hs h cap c v hp tp e
  exact (eq u hu).trans (eq z hz).symm

theorem center_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (fast : (k 4/Growth.Y k+centerGain k m)*E < m) : Cut.ClassGlobal k m E R := by
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm.le (fun e => (hm.ne' e).elim)
  apply Cut.class_global hk he hr hm.le (fun e => (hm.ne' e).elim)
  intro S hs _
  have cap (z) (hz : z ∈ S) : z 0 ≤ E := by
    have t : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
    have n := hs.nonneg z hz
    linarith only [t,n 1,n 2,n 3,n 5,n 7]
  apply center_collapse hk hm hs hp tp cap
  have y := Growth.Y_pos hk
  have id := div_mul_cancel₀ (k 4) y.ne'
  linarith only [mul_lt_mul_of_pos_right fast y,relay_supply hk hm hp tp,
    congrArg (fun t => t*E) id]

#print axioms center_collapse
#print axioms center_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
