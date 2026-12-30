import NetSlowCoreRepeat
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
theorem cone_core (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ →
      ∀ S, Core k m E R S →
      (2*exitSlope P*speed k E R ≤ k 6+k 7 ∨
       (speed k E R = k 7 ∧ ∀ z ∈ S,
        2*exitSlope P*speed k E R ≤ k 5*(z 4+z 3))) →
      S.Subsingleton := by
  obtain ⟨δ,pδ,run⟩ := linear_failure pp
  obtain ⟨mc,gc,ec,ε,pε,lim⟩ := cone_limits pp
  refine ⟨min δ ε,lt_min pδ pε,?_⟩
  intro k m E R hk w o he hr pm slow S hs ex
  obtain ⟨s,r⟩ := lt_min_iff.mp slow
  have hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z := fun h => False.elim (pm.ne' h)
  by_cases bad : Cut.ClassGlobal k m E R
  · exact global_core hk he hs hw bad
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
  linarith only [h u hu,h v hv]

/-- The low-capture witness is in the original core. -/
theorem local_witness (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ → speed k E R = k 7 →
      ∀ S, Core k m E R S → ¬ S.Subsingleton →
      ∃ z ∈ S, k 5*(z 4+z 3) < 2*exitSlope P*speed k E R := by
  obtain ⟨δ,pδ,h⟩ := cone_core pp
  refine ⟨δ,pδ,?_⟩
  intro k m E R hk w o he hr pm slow e S hs hns
  by_contra! high
  exact hns (h hk w o he hr pm slow S hs (.inr ⟨e,high⟩))

/-- The minimized score differs from the dosage functional by a constant. -/
theorem dosage_score (hs : Core k m E R S) (hu : u ∈ S) (ξ : ℝ) :
    E*ξ + score ξ u = u 3 + u 4 + ξ*mobile u := by
  have te : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  unfold score mobile
  linear_combination -ξ*te

/-- The manuscript constants suffice, using the AM-GM improvement in the floor test. -/
theorem dosage (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hs : Core k m E R S) (hu : u ∈ S) (eq : h = m+k 7)
    (pq : 1 ≤ q) (sm : 10*q*C*h ≤ 1)
    (bound : mobile u ≤ C*h*E) (large : 12*q^2*h ≤ k 5*E) :
    q*h ≤ k 5*(u 3+u 4) := by
  have ph : 0 < h := eq.symm ▸ add_pos_of_nonneg_of_pos hm (hk 7)
  have p := zero_lt_one.trans_le pq
  let ξ := 10*q^2*h/(k 5*E)
  have pp := mul_pos (hk 5) he
  have pos : 0 < ξ := div_pos (by positivity) pp
  have val : k 5*E*ξ = 10*q^2*h := mul_div_cancel₀ _ pp.ne'
  have one : ξ ≤ 1 := (div_le_one pp).mpr (by linarith [mul_pos (sq_pos_of_pos p) ph])
  obtain ⟨z,hz,mn,bal⟩ := floor_balance hk hm hs hu pos one
  rw [← eq] at bal
  have nz := hs.nonneg z hz
  have loss : k 5*ξ*mobile u ≤ q*h := by
    linarith only [mul_le_mul_of_nonneg_left bound (mul_pos (hk 5) pos).le,
      congrArg (fun x => x*C*h) val,mul_le_mul_of_nonneg_right sm (mul_pos p ph).le]
  by_contra! lt
  have low : k 5*(E*ξ+score ξ z) < 2*q*h := by
    linarith only [lt,loss,mul_le_mul_of_nonneg_left mn (hk 5).le,
      congrArg (fun x => k 5*x) (dosage_score hs hu ξ)]
  have a : k 5*(z 3+z 4) < 2*q*h := by
    rw [dosage_score hs hz] at low
    have n : 0 ≤ mobile z := by unfold mobile; linarith [nz 0,nz 1,nz 2,nz 7]
    linarith only [low,mul_nonneg (mul_pos (hk 5) pos).le n]
  have c : E ≤ 2*z 5 := by
    apply le_of_mul_le_mul_left _ (mul_pos (hk 5) pos)
    unfold score at low
    linarith only [low,val,mul_nonneg (hk 5).le (nz 4),
      mul_nonneg (mul_nonneg (hk 5).le (sub_nonneg.mpr one)) (nz 3),
      mul_le_mul_of_nonneg_right pq (mul_pos p ph).le,mul_pos p ph]
  have te : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have b := bal (by linarith only [te,c,nz 0,nz 1,nz 2,nz 7])
  have l := mul_self_lt_mul_self (mul_nonneg (hk 5).le (add_nonneg (nz 3) (nz 4))) a
  linarith only [l,sq_nonneg (k 5*(z 3-z 4)),mul_le_mul_of_nonneg_left b (hk 5).le,
    mul_le_mul_of_nonneg_left c (mul_pos (mul_pos (hk 5) pos) ph).le,congrArg (fun x => x*h) val,
    sq_nonneg (q*h)]

#print axioms cone_core
#print axioms local_witness
#print axioms dosage
end
end GlobalEnvZ.Crossing.Net.SlowCore
