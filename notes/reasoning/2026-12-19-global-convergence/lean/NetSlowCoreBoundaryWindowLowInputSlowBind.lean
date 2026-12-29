import NetSlowCoreBoundaryWindowLowInputTurnover
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

theorem capped_bind {r T : ℝ} (rp : 0 < r) (ru : r ≤ 1) (tu : 1 ≤ T) :
    ∃ q : ℝ, 0 < q ∧ ∀ {k : Nine.Rates} {E R m P : ℝ},
    (∀ i, 0 < k i) → 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
    k 1/k 0 ∈ Icc r T → k 9/k 10 ∈ Icc r T →
    input k ≤ q*min (k 0) (k 10) →
    (E ≤ P ∨ 0 < m ∧ feed k m*E ≤ m*P) → k 5*(R+P) ≤ q*(k 6+k 7+m) →
    share k*k 5*P ≤ q*(drive k+m) → Cut.ClassGlobal k m E R := by
  obtain ⟨σ,δ,η,q,c⟩ := rare_cut rp T
  refine ⟨q,c.pq,?_⟩
  intro k E R m P hk he hr hm hy ab no low cap bind cost
  have lim (x : ℝ) (l : x ≤ E) (h : m*x ≤ feed k m*E) : x ≤ P := by
    rcases cap with e|⟨p,t⟩
    · exact l.trans e
    exact le_of_mul_le_mul_left (h.trans t) p
  have a := hk 0
  have o := hk 10
  have e := c.pη
  have p := c.pσ
  have b := c.pq
  have al := (le_div_iff₀ a).mp ab.1
  have au := (div_le_iff₀ a).mp ab.2
  have nl := (le_div_iff₀ o).mp no.1
  have nu := (div_le_iff₀ o).mp no.2
  have la := low.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) b.le)
  have lo := low.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) b.le)
  have qe : q ≤ η/2 := by linarith only [c.hq3,mul_le_mul_of_nonneg_left ru e.le]
  have qe' : q ≤ η := by linarith
  have qs : 200*q ≤ σ*η := by
    linarith only [c.hq0,mul_le_mul_of_nonneg_left ru (mul_pos p e).le]
  apply rare_global (σ:=σ) (δ:=δ) hk hm he hr hy e _ (lo.trans (mul_le_mul_of_nonneg_right qe o.le))
  refine ⟨⟨c.pδ,c.hδ0.le,?_,c.hη1,?_,?_⟩,p,c.hη0.le,c.hσ0.le,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply le_trans _ c.hδ1.le
    have tp := lt_of_lt_of_le one_pos tu
    have dp := c.pδ
    have u : T ≤ T/r := (le_div_iff₀ rp).mpr (by nlinarith)
    exact mul_le_mul_of_nonneg_left (add_le_add_right (ab.2.trans u) _) dp.le
  · linarith only [la,mul_le_mul_of_nonneg_right qs a.le]
  · linarith only [lo,mul_le_mul_of_nonneg_right qs o.le]
  · linarith only [mul_le_mul_of_nonneg_right c.hσ1.le a.le,
      mul_le_mul_of_nonneg_left au p.le,mul_le_mul_of_nonneg_right ru a.le]
  · right
    intro x l h
    have j : 0 < share k := div_pos (hk 7) (add_pos (hk 6) (hk 7))
    exact (mul_le_mul_of_nonneg_left (lim x l h) (mul_pos j (hk 5)).le).trans
      (cost.trans (mul_le_mul_of_nonneg_right qe'
        (add_pos_of_pos_of_nonneg (drive_bounds hk).1 hm).le))
  · intro x l h
    exact (mul_le_mul_of_nonneg_left (add_le_add_right (lim x l h) _) (hk 5).le).trans
      (bind.trans (mul_le_mul_of_nonneg_right qe'
        (add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm).le))
  · unfold Margin
    have h : 4000*(2*σ)*(k 9+3*k 10) ≤ r*k 10 := by
      linarith only [mul_le_mul_of_nonneg_right c.hσ2.le o.le,
        mul_le_mul_of_nonneg_left nu p.le,
        mul_le_mul_of_nonneg_left (show k 10 ≤ T*k 10 by nlinarith) p.le]
    exact le_min (h.trans nl) (h.trans (by nlinarith))
  · exact la.trans (mul_le_mul_of_nonneg_right qe' a.le)
  · linarith only [la,al,mul_le_mul_of_nonneg_right c.hq5.le a.le]
  · linarith only [mul_le_mul_of_nonneg_right lo a.le,
      mul_le_mul_of_nonneg_right c.hq7.le (mul_pos a o).le,
      mul_le_mul_of_nonneg_right al (mul_pos e o).le]
  linarith only [la,mul_le_mul_of_nonneg_right c.hq7.le a.le,
    mul_le_mul_of_nonneg_left al e.le]

theorem slow_bind {r T : ℝ} (rp : 0 < r) (ru : r ≤ 1) (tu : 1 ≤ T) :
    ∃ q : ℝ, 0 < q ∧ ∀ {k : Nine.Rates} {E R m : ℝ},
    (∀ i, 0 < k i) → 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
    k 1/k 0 ∈ Icc r T → k 9/k 10 ∈ Icc r T →
    input k ≤ q*min (k 0) (k 10) → k 5*(R+E) ≤ q*(k 6+k 7) →
    share k*k 5*E ≤ q*(drive k+m) → Cut.ClassGlobal k m E R := by
  obtain ⟨q,p,h⟩ := capped_bind rp ru tu
  refine ⟨q,p,?_⟩
  intro k E R m hk he hr hm hy ab no low bind cost
  exact h hk he hr hm hy ab no low (Or.inl le_rfl)
    (by linarith only [bind,mul_nonneg p.le hm]) cost

theorem growth_bind {r T : ℝ} (rp : 0 < r) (ru : r ≤ 1) (tu : 1 ≤ T) :
    ∃ q : ℝ, 0 < q ∧ ∀ {k : Nine.Rates} {E R m : ℝ},
    (∀ i, 0 < k i) → 0 < E → 0 < R → 0 < m →
    k 1/k 0 ∈ Icc r T → k 9/k 10 ∈ Icc r T →
    input k ≤ q*min (k 0) (k 10) → k 5*R ≤ q*(k 6+k 7+m) →
    k 5*feed k m*E ≤ q*m^2 → Cut.ClassGlobal k m E R := by
  obtain ⟨q,p,h⟩ := capped_bind rp ru tu
  refine ⟨q/2,half_pos p,?_⟩
  intro k E R m hk he hr hm ab no low bind cost
  let P := feed k m*E/m
  have eq : m*P = feed k m*E := mul_div_cancel₀ _ hm.ne'
  have cap : k 5*P ≤ q/2*m := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [cost,congrArg (fun x => k 5*x) eq]
  apply h (P:=P) hk he hr hm.le (by intro e; exact (hm.ne' e).elim) ab no
    (low.trans (mul_le_mul_of_nonneg_right (half_le_self p.le) (le_min (hk 0).le (hk 10).le)))
    (Or.inr ⟨hm,eq.ge⟩)
  · linarith only [cap,bind,mul_pos p (add_pos (hk 6) (hk 7))]
  have j : share k ≤ 1 := (div_le_one (add_pos (hk 6) (hk 7))).mpr (by linarith [hk 6])
  have jp : 0 < share k := div_pos (hk 7) (add_pos (hk 6) (hk 7))
  linarith only [mul_le_mul_of_nonneg_left cap jp.le,
    mul_le_mul_of_nonneg_right j (mul_pos p hm).le,mul_pos p hm,mul_pos p (drive_bounds hk).1]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.growth_bind
#print axioms Rim.Window.LowInput.capped_bind
#print axioms Rim.Window.LowInput.slow_bind
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
