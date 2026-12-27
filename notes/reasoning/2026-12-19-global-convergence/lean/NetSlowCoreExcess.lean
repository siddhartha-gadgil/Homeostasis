import NetSlowCoreReserve
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut

theorem excess {lo hi G : ℝ} (plo : 0 < lo) (ord : lo ≤ hi) (pg : 0 < G) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i < 5 ∨ 8 < i → lo ≤ k i ∧ k i ≤ hi) →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m →
        G ≤ k 8*(R-E-Growth.Y k) → G ≤ k 5*(R-E-Growth.Y k) →
        speed k E R < σ → k 8*capacity k E R < σ → ClassGlobal k m E R := by
  obtain ⟨u,hu,bound⟩ := box_min plo ord (fun j => -ceiling j)
    (fun _ h => (continuous_ceiling h).neg)
  let H := ceiling u
  have ph : 0 < H := ceiling_pos hu
  let L := min (G/2) (G/(2*H))
  have pl : 0 < L := by unfold L; positivity
  have a : L ≤ G/2 := min_le_left _ _
  have b : L ≤ G/(2*H) := min_le_right _ _
  obtain ⟨j,hj,mn⟩ := box_min plo ord (fun j => cutoff j L)
    (fun _ hk => continuous_cutoff hk pl)
  refine ⟨cutoff j L,positive hj pl,?_⟩
  intro k hk bounds E R m he hr hm hg hb slow small
  have cmp := (mn k hk bounds).trans_eq (cutoff_eq hk)
  have pos := pos_of_mul_pos_right (pg.trans_le hg) (hk 8).le
  have hH : k 8*ceiling k ≤ H := by
    rw [← scaled_ceiling hk,show seven k 8 = 1 by rfl,one_mul]
    exact neg_le_neg_iff.mp (bound k hk bounds)
  apply global_reserve hk he hr hm (fun _ => by linarith only [pos,he]) pl
    (Or.inr (reserve_le hk pl hH (by linarith only [a]) ?_ hg hb))
    (slow.trans_le cmp) (small.trans_le cmp)
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp b

theorem excess_speed {lo hi G M : ℝ} (plo : 0 < lo) (ord : lo ≤ hi)
    (pg : 0 < G) (pM : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (∀ i, i < 5 ∨ 8 < i → lo ≤ k i ∧ k i ≤ hi) →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m →
        G ≤ k 8*(R-E-Growth.Y k) → G ≤ k 5*(R-E-Growth.Y k) →
        k 8*E ≤ M → k 7 < δ → ClassGlobal k m E R := by
  obtain ⟨σ,ps,h⟩ := excess plo ord pg
  refine ⟨min σ (σ/M),lt_min ps (div_pos ps pM),?_⟩
  intro k hk bounds E R m he hr hm hg hb cap slow
  obtain ⟨a,b⟩ := lt_min_iff.mp slow
  apply h k hk bounds E R m he hr hm hg hb (lt_of_le_of_lt (min_le_left _ _) a)
  apply lt_of_le_of_lt _ ((lt_div_iff₀ pM).mp b)
  have u : capacity k E R ≤ k 7*E :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 7).le)
  linarith only [mul_le_mul_of_nonneg_left u (hk 8).le,
    mul_le_mul_of_nonneg_left cap (hk 7).le]

#print axioms excess
#print axioms excess_speed
end SlowCore
end
end GlobalEnvZ.Crossing.Net
