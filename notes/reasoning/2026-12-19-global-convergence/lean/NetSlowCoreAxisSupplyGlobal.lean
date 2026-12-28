import NetSlowCoreAxisSupplyCore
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



theorem supply_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (rate : m*s = k 10+supplyRate k m)
    (margin : 2*k 1*s*(k 8*v 6)+(k 0+m)*(k 8*E)*max (s-1) 0 <
      (k 0+m)*(k 9+k 10+m)+m*(k 8*v 6)) : Cut.ClassGlobal k m E R := by
  apply Cut.class_global hk he hr hm.le (fun e => (hm.ne' e).elim)
  intro S hs _
  have eq (u) (hu : u ∈ S) := supply_core hk hm hs hp tp hu rate margin
  exact fun u hu z hz => (eq u hu).trans (eq z hz).symm

theorem supply_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (out : k 10+supplyRate k m ≤ m)
    (feed : 2*k 2*k 4*(k 10+supplyRate k m) ≤ m*(m+k 10)*(k 3+k 4+m)) :
    Cut.ClassGlobal k m E R := by
  obtain ⟨v,hp,tp⟩ := positive_reference hk he hr hm.le (fun e => (hm.ne' e).elim)
  let s := (k 10+supplyRate k m)/m
  have rate : m*s = k 10+supplyRate k m := mul_div_cancel₀ _ hm.ne'
  have sm : s ≤ 1 := (div_le_one hm).mpr out
  apply supply_test hk hm he hr hp tp rate
  rw [max_eq_right (sub_nonpos.mpr sm),mul_zero,add_zero]
  apply supply_balance hk hm hp
  apply le_of_mul_le_mul_left _ hm
  rw [← rate] at feed
  linarith only [feed]

#print axioms supply_test
#print axioms supply_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
