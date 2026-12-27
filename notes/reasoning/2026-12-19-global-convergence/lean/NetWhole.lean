import NetZone
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Wide
open MeasureTheory
variable {n : ℝ}

theorem whole (band : Region k n) (he : 0 < E) (ab : Supply k n E R) :
    Robust.good (k,1,E,R) := by
  have pn : 0 < n := by linarith [band.big]
  have hr : 0 < R := by
    have l : 0 < 3/8*cycle k*R := lt_of_lt_of_le (by positivity) ab
    exact pos_of_mul_pos_right l (mul_nonneg (by norm_num) (time_pos band).le)
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists band.pos one_pos he hr
  obtain ⟨L,e,a,d,g,w,c,pe,cover⟩ := zone band hr ab hp
  by_contra bad
  obtain ⟨δ,pd,μ,pr,st,eq⟩ := (failure band.pos one_pos he hr).mp bad
  have station : Stationary k 1 μ := st
  let P := dev E R p phos
  let f : Lin → C(pool E R,ℝ) := energy k 1 E R p
  let F := e • f phos + c • f L + w • f (pick 0) + (e/8) • (P*P) +
    a • f stock + d • f mid + g • f total
  have h : avg μ F ≤ avg μ 0 := by
    let := isCompact_iff_compactSpace.mp (pool_compact E R)
    change (∫ x, F x ∂μ) ≤ ∫ x, (0 : C(pool E R,ℝ)) x ∂μ
    apply integral_mono_ae (F.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_zero _ _ _)
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact cover x.val x.property (regime band ab station hx)
  unfold F f at h
  simp only [map_zero,map_add,map_smul,smul_eq_mul,energy_zero station,
    zero_add,mul_zero,add_zero] at h
  apply pd.not_ge
  rw [← eq]
  exact still station hp (nonpos_of_mul_nonpos_right h (by positivity))

end Wide
#print axioms Wide.whole
end
end GlobalEnvZ.Crossing.Net
