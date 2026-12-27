import NetSlowRow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open MeasureTheory
namespace Fixed

theorem below_threshold {b : ℝ} (hb : 0 < b) (ub : b ≤ 3/5) :
    Robust.good (rates b,1,3.2,500) := by
  have hk : ∀ i, 0 < rates b i := by intro i; fin_cases i <;> norm_num [rates]; exact hb
  have hm : (0:ℝ) < 1 := one_pos
  have he : (0:ℝ) < 3.2 := by norm_num
  have hr : (0:ℝ) < 500 := by norm_num
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk hm he hr
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure hk hm he hr).mp bad
  have station : Stationary (rates b) 1 μ := st
  let P := dev 3.2 500 p phos
  let e : Lin → C(pool 3.2 500,ℝ) := energy (rates b) 1 3.2 500 p
  let f := e phos + (200:ℝ) • e (pick 5) + (16:ℝ) • e (pick 7) + (3/16:ℝ) • (P*P) +
    (18000:ℝ) • e stock + (90:ℝ) • e mid + (75:ℝ) • e total
  have h : avg μ f ≤ avg μ 0 := by
    let := isCompact_iff_compactSpace.mp (pool_compact 3.2 500)
    change (∫ x, f x ∂μ) ≤ ∫ x, (0 : C(pool 3.2 500,ℝ)) x ∂μ
    apply integral_mono_ae (f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_zero _ _ _)
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    have nn : ∀ i, 0 ≤ x.val i := x.property.1
    have rx : x.val 4+x.val 5+x.val 6+x.val 7 = 500 := congrFun x.property.2 1
    have q := reserve station hk hm hx
    norm_num [cycle,rates] at q
    exact slow_row hb ub hp x.property (by linarith only [q,rx,nn 5,nn 7])
  unfold f e at h
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at h
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right h (by norm_num))

theorem all_transfer {b : ℝ} (hb : 0 < b) :
    Robust.good (rates b,1,3.2,500) := by
  rcases le_total b (3/5) with h|h
  · exact below_threshold hb h
  exact above h

end Fixed
#print axioms Fixed.all_transfer
end
end GlobalEnvZ.Crossing.Net
