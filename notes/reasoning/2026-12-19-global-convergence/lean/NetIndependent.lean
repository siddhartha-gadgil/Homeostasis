import NetBothStorage
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Both
variable {b k : ℝ}
local notation "K" => rates b k
local notation "SteadyAt" => Growth.PositiveSteady K 1 3.2 500 p

open MeasureTheory

theorem independent (hb : 0 < b) (hk : 0 < k) : Robust.good (K,1,3.2,500) := by
  have hs : ∀ i, 0 < K i := by intro i; fin_cases i <;> norm_num [rates] <;> assumption
  have hm : (0:ℝ) < 1 := one_pos
  have he : (0:ℝ) < 3.2 := by norm_num
  have hr : (0:ℝ) < 500 := by norm_num
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hs hm he hr
  obtain ⟨L,a,d,g,w,c,power_bound⟩ := storage hb hk hp
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hs hm he hr).mp bad
  have station : Stationary K 1 μ := st
  let P := dev 3.2 500 p phos
  let e : Lin → C(pool 3.2 500,ℝ) := energy K 1 3.2 500 p
  let f := e phos + c • e L + w • e (pick 0) + (1/8:ℝ) • (P*P) +
    a • e stock + d • e mid + g • e total
  have h : avg μ f ≤ avg μ 0 := by
    let := isCompact_iff_compactSpace.mp (pool_compact 3.2 500)
    change (∫ x, f x ∂μ) ≤ ∫ x, (0 : C(pool 3.2 500,ℝ)) x ∂μ
    apply integral_mono_ae (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_zero _ _ _)
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    have q := reserve station hs hm hx
    norm_num [cycle,rates] at q
    exact power_bound x.val x.property (by linarith only [q])
  unfold f e at h
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at h
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right h (by norm_num))

theorem stimulated (hb : 10 ≤ b) (hk : 0 < k) (hp : SteadyAt) :
    0.24*500 ≤ V p ∧ V p ≤ 0.28*500 ∧
    9.5*k*p 0 ≤ p 7 ∧ p 7 ≤ 35/3*k*p 0 := by
  obtain ⟨l,u⟩ := (limits (by linarith) hp).2.2.2 hb
  have r := rows hp
  have e := r.remove
  have a := hp.1 0
  have z := hp.1 1
  have t := hp.1 2
  have d := hp.1 3
  have c := hp.1 5
  have h := hp.1 7
  norm_num [V] at l u ⊢
  have l' : 114 ≤ p 6 := by have := r.mass; norm_num at this; linarith
  have u' : p 6 ≤ 140 := by linarith
  exact ⟨l,u,by linarith only [e,mul_le_mul_of_nonneg_left l' (mul_pos hk a).le],
    by linarith only [e,mul_le_mul_of_nonneg_left u' (mul_pos hk a).le]⟩

#print axioms stimulated

end Both
#print axioms Both.independent
end
end GlobalEnvZ.Crossing.Net
