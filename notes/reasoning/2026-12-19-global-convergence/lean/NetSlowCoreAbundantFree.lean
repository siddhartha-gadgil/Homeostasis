import NetSlowCoreAxisStockGlobal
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



theorem abundant_free (pw : 1 ≤ W) :
    ∃ B > 0, ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k W → k 10 ≤ W →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      ¬ Cut.ClassGlobal k m E R →
      Growth.Y k ≤ B*E ∧ ∀ S, Core k m E R S →
        (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) → ∀ z ∈ S, R-z 4 ≤ B*E := by
  obtain ⟨a,pa,axes⟩ := uniform_axes pw
  have p := zero_lt_one.trans_le pw
  have po : 0 < outputLimit W := by unfold outputLimit; positivity
  refine ⟨W^4/a+outputLimit W+1,by positivity,?_⟩
  intro k m E R hk w o he hr hm hy bad
  have floor : a*(k 9+k 10) ≤ k 8*min E R :=
    le_of_not_gt (fun h => bad (axes hk w o he hr hm hy h))
  have y := Growth.Y_pos hk
  have small : Growth.Y k ≤ W^4/a*E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ pa]
    apply le_of_mul_le_mul_left _ (hk 8)
    have f := floor.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 8).le)
    linarith only [mul_le_mul_of_nonneg_left f (pow_pos p 4).le,
      mul_le_mul_of_nonneg_right (setpoint_upper hk w) pa.le]
  refine ⟨by linarith only [small,mul_pos po he,he],?_⟩
  intro S hs hw z hz
  have n := hs.nonneg z hz
  have e : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have r : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have cap : mobile z ≤ E := by unfold mobile; linarith only [e,n 3,n 5]
  have ly := (window_output hk w y.le
    (show Growth.Y k ≤ W*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right pw y.le])).2
  have fac : Cut.factor k ≤ outputLimit W :=
    le_of_mul_le_mul_right (le_trans (le_add_of_nonneg_left y.le) ly) y
  linarith only [active hk he hm hs hw z hz,small,e,r,n 0,n 1,n 2,n 3,
    mul_le_mul_of_nonneg_left cap (Cut.factor_pos hk).le,mul_le_mul_of_nonneg_right fac he.le]

#print axioms abundant_free
end
end GlobalEnvZ.Crossing.Net.SlowCore
