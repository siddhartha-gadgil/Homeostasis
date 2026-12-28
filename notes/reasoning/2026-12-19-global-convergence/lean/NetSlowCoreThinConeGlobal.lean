import NetSlowCoreThinConeLimit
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


set_option maxHeartbeats 2800000 in
theorem cone_global (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ →
      (2*exitSlope P*speed k E R ≤ k 6+k 7 ∨
       (speed k E R = k 7 ∧ ∀ S, Core k m E R S → ∀ z ∈ S,
        2*exitSlope P*speed k E R ≤ k 5*(z 4+z 3))) →
      Cut.ClassGlobal k m E R := by
  obtain ⟨δ,pδ,run⟩ := linear_failure pp
  obtain ⟨mc,gc,ec,ε,pε,lim⟩ := cone_limits pp
  refine ⟨min δ ε,lt_min pδ pε,?_⟩
  intro k m E R hk w o he hr pm slow ex
  obtain ⟨s,r⟩ := lt_min_iff.mp slow
  by_contra bad
  have cap := (run hk w o he hr pm s bad).2
  let η := speed k E R
  have pe : 0 < η := speed_pos hk he hr
  have p := zero_lt_one.trans_le pp
  have py := Growth.Y_pos hk
  have pn := add_pos (hk 9) (hk 10)
  obtain ⟨sm,qg,ts⟩ := lim η pe r
  let t := graphSlope P*η
  let q := exitSlope P*η
  let g := 1/(2*P)
  have pt : 0 < t := mul_pos gc pe
  have pq : 0 < q := mul_pos ec pe
  have gg : 2*P*g = 1 := mul_div_cancel₀ _ (by positivity : 2*P ≠ 0)
  have al : 2*η ≤ g*t := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*P by positivity)
    rw [← mul_assoc (2*P) g,gg,one_mul]
    unfold t graphSlope
    linarith only [mul_pos (mul_pos mc (pow_pos p 4)) pe]
  have os : 8*t*k 10*coneBase P ≤ q := by
    have cb : 0 < coneBase P := by unfold coneBase; positivity
    unfold q exitSlope t
    linarith only [pe,mul_le_mul_of_nonneg_left o (mul_pos (mul_pos gc pe) cb).le]
  have bl : 16*η ≤ q := by
    have cb : 0 < coneBase P := by unfold coneBase; positivity
    unfold q exitSlope
    linarith only [mul_pos (mul_pos (mul_pos gc p) cb) pe]
  obtain ⟨ω,pw,half,sl,j1,j2⟩ := transfer_weight hk pt pe rfl al bl
  have ly := (window_output hk w py.le
    (show Growth.Y k ≤ P*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right pp py.le])).2
  have fac : Cut.factor k ≤ outputLimit P :=
    le_of_mul_le_mul_right (le_trans (le_add_of_nonneg_left py.le) ly) py
  apply bad
  apply Cut.class_global hk he hr pm.le (fun h => False.elim (pm.ne' h))
  intro S hs hw
  apply cone_collapse hk he hr hs pm pp pq pw (t := t)
  intro u hu v hv
  have y : v 6 ≤ 2*Growth.Y k := by
    have b : mobile v ≤ mobileSlope P*η*Growth.Y k := cap S hs v hv
    linarith only [active hk he pm.le hs hw v hv,
      mul_le_mul_of_nonneg_left b (Cut.factor_pos hk).le,
      mul_le_mul_of_nonneg_right fac (mul_pos (mul_pos mc pe) py).le,
      mul_le_mul_of_nonneg_right sm py.le]
  have low : k 8*v 6 ≤ 2*P^4*(k 9+k 10) := by
    linarith only [setpoint_upper hk w,mul_le_mul_of_nonneg_left y (hk 8).le]
  have small : k 8*u 0 ≤ (k 9+k 10)*t := by
    have b : mobile u ≤ mobileSlope P*η*Growth.Y k := cap S hs u hu
    have n := hs.nonneg u hu
    unfold mobile at b
    have a : u 0 ≤ mobileSlope P*η*Growth.Y k := by linarith only [b,n 1,n 2,n 7]
    unfold t graphSlope
    linarith only [mul_le_mul_of_nonneg_left a (hk 8).le,
      mul_le_mul_of_nonneg_left (setpoint_upper hk w) (mul_pos mc pe).le,mul_pos (mul_pos pn p) pe]
  apply cone_forces hk w hs hu hv low small pq pt pw gg.le qg ts os j1 j2 _ sl
  rcases ex with ex|⟨eq,h⟩
  · left
    unfold q η
    linarith only [ex]
  right
  refine ⟨half eq,?_⟩
  unfold q η
  linarith only [h S hs u hu,h S hs v hv]

#print axioms cone_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
