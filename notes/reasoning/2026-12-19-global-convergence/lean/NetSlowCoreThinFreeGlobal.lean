import NetSlowCoreThinFreePeak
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


def captureSlope (P : ℝ) := 64*(1+exitSlope P)^2*(driftCost (2*P)+1)

set_option maxHeartbeats 2600000 in
theorem free_global (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ →
      (2*exitSlope P*speed k E R ≤ k 6+k 7 ∨
       captureSlope P*speed k E R ≤ k 5*E) → Cut.ClassGlobal k m E R := by
  obtain ⟨δ,pδ,run⟩ := linear_failure pp
  obtain ⟨ε,pε,gl⟩ := cone_global pp
  obtain ⟨mc,_,ec,τ,pτ,lim⟩ := cone_limits pp
  have p := zero_lt_one.trans_le pp
  have dc := driftCost_pos (show 1 ≤ 2*P by linarith)
  have fc : 0 < freeCost P := by unfold freeCost spanCost carry; positivity
  let q := 1+exitSlope P
  have pq : 1 ≤ q := le_add_of_nonneg_right ec.le
  have po := zero_lt_one.trans_le pq
  let B := 32*q*freeCost P*(driftCost (2*P)+1)
  have bp : 0 < B := by unfold B; positivity
  refine ⟨min (min δ ε) (min τ (1/B)),by positivity,?_⟩
  intro k m E R hk w o he hr pm slow ex
  obtain ⟨⟨s,r⟩,t,b⟩ := (by simpa only [lt_min_iff] using slow :
    (speed k E R < δ ∧ speed k E R < ε) ∧
      speed k E R < τ ∧ speed k E R < 1/B)
  by_contra bad
  have pe := speed_pos hk he hr
  have miss : k 6+k 7 < 2*exitSlope P*speed k E R :=
    lt_of_not_ge (fun h => bad (gl hk w o he hr pm r (.inl h)))
  have large := ex.resolve_left miss.not_ge
  have eq : speed k E R = k 7 := by
    have c : 2*exitSlope P ≤ captureSlope P := by
      unfold captureSlope
      linarith only [ec,sq_nonneg (exitSlope P),show 0 < (1+exitSlope P)^2*driftCost (2*P) from mul_pos (sq_pos_of_pos po) dc]
    have l : k 6+k 7 ≤ k 5*(R+E) := by
      linarith only [large,miss,mul_le_mul_of_nonneg_right c pe.le,mul_pos (hk 5) hr]
    unfold speed
    apply min_eq_left
    rw [le_div_iff₀ (add_pos (hk 6) (hk 7))]
    linarith only [mul_le_mul_of_nonneg_right l (hk 7).le]
  obtain ⟨ml,cap⟩ := run hk w o he hr pm s bad
  have h : m+k 7 ≤ (driftCost (2*P)+1)*speed k E R := by linarith only [ml,eq]
  have sm : 32*q*freeCost P*(m+k 7) ≤ 1 := by
    have a := (lt_div_iff₀ bp).mp b
    unfold B at a
    linarith only [a,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32*q*freeCost P)]
  have lo : 64*q^2*(m+k 7) ≤ k 5*E := by
    change 64*q^2*(driftCost (2*P)+1)*speed k E R ≤ k 5*E at large
    linarith only [large,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 64*q^2)]
  apply bad
  apply gl hk w o he hr pm r
  right
  refine ⟨eq,?_⟩
  intro S hs z hz
  have hw : m = 0 → ∀ i ∈ S, 0 < Critical.W k i := fun e => False.elim (pm.ne' e)
  have py := Growth.Y_pos hk
  have ly := (window_output hk w py.le
    (show Growth.Y k ≤ P*Growth.Y k by linarith only [mul_le_mul_of_nonneg_right pp py.le])).2
  have fac : Cut.factor k ≤ outputLimit P :=
    le_of_mul_le_mul_right (le_trans (le_add_of_nonneg_left py.le) ly) py
  have y (i) (hi : i ∈ S) : i 6 ≤ 2*Growth.Y k := by
    have c : mobile i ≤ mobileSlope P*speed k E R*Growth.Y k := cap S hs i hi
    linarith only [active hk he pm.le hs hw i hi,mul_le_mul_of_nonneg_left c (Cut.factor_pos hk).le,
      mul_le_mul_of_nonneg_right fac (mul_pos (mul_pos mc pe) py).le,
      mul_le_mul_of_nonneg_right (lim _ pe t).1 py.le]
  have a := free_linear hk pm.le he hs hz rfl pq sm (free_upper hk pm.le he hs hz w y) lo
  rw [eq]
  unfold q at a
  linarith only [a,pm,mul_pos ec pm,hk 7]

#print axioms free_global
end
end GlobalEnvZ.Crossing.Net.SlowCore
