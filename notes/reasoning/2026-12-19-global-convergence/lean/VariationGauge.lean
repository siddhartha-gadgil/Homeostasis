import VariationForm
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding

def gauge (k : Nine.Rates) (z : Covector Species) :=
  max ((z (P k))^2) (max ((z (Q k))^2) ((z (W k))^2))

theorem dominates (k : Nine.Rates) (z : Covector Species) {v : Species}
    (hv : v ∈ probes k) : (z v)^2 ≤ gauge k z := by
  rcases hv with h|h|h <;> change v = _ at h <;> subst v
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  exact le_max_of_le_right (le_max_right _ _)

theorem attains (k : Nine.Rates) (z : Covector Species) :
    ∃ v ∈ probes k, gauge k z = (z v)^2 := by
  unfold gauge
  rcases max_choice ((z (P k))^2) (max ((z (Q k))^2) ((z (W k))^2)) with a|a
  · exact ⟨P k,by simp [probes],a⟩
  rcases max_choice ((z (Q k))^2) ((z (W k))^2) with b|b
  · exact ⟨Q k,by simp [probes],a.trans b⟩
  exact ⟨W k,by simp [probes],a.trans b⟩

theorem gauge_form (d : Projection) (k : Nine.Rates) : d.Form (gauge k) := by
  refine ⟨by unfold gauge; fun_prop,?_,?_⟩
  · intro z
    unfold gauge
    rw [d.cut_apply _ (show envzCons (P k) = 0 by simp [P]),
      d.cut_apply _ (show envzCons (Q k) = 0 by simp [Q]),
      d.cut_apply _ (show envzCons (W k) = 0 by simp [W])]
  intro r z
  simp [gauge,mul_pow,mul_max_of_nonneg _ _ (sq_nonneg r)]

theorem transfer_form (d : Projection) : d.Form (fun z => (z (C-U))^2) := by
  refine ⟨by fun_prop,fun z => ?_,fun r z => ?_⟩
  · simp only [d.cut_apply _ (show envzCons (C-U) = 0 by simp)]
  simp [mul_pow]

theorem grows {f : ℝ → ℝ} (c : Continuous f)
    (up : ∀ t, 0 < f t → ∀ᶠ s in 𝓝[>] (0:ℝ), f t < f (t+s))
    (p : 0 < f 0) : f 0 < f 1 := by
  obtain ⟨t,ht,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num))
    c.continuousOn
  have z := mx (left_mem_Icc.mpr zero_le_one)
  have a {t : ℝ} (ht : t ∈ Icc 0 1) (e : f 0 ≤ f t) (lt : t < 1) :
      ∃ u ∈ Icc 0 1, f t < f u := by
    have pos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
    obtain ⟨s,ps,l,b⟩ := (pos.and ((up t (p.trans_le e)).and
      ((eventually_lt_nhds (show 0 < 1-t by linarith)).filter_mono nhdsWithin_le_nhds))).exists
    exact ⟨t+s,⟨add_nonneg ht.1 ps.le,by linarith⟩,l⟩
  have e : t = 1 := by
    by_contra ne
    obtain ⟨u,hu,l⟩ := a ht z (lt_of_le_of_ne ht.2 ne)
    exact l.not_ge (mx hu)
  subst t
  obtain ⟨u,hu,l⟩ := a (left_mem_Icc.mpr zero_le_one) le_rfl zero_lt_one
  exact l.trans_le (mx hu)

end Binding
end
end GlobalEnvZ.Variation
