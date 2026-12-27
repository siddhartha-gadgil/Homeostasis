import VariationQuotient
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

def minor (f w : Species) (i j : Fin 8) := f i * w j - f j * w i

theorem minor_bound {f w : Species} {c A B : ℝ} (hf : ‖f‖ ≤ A)
    (hw : ‖w - c • f‖ ≤ B) (i j : Fin 8) : |minor f w i j| ≤ A*B + A*B := by
  have e : minor f w i j = minor f (w-c • f) i j := by simp [minor]; ring
  have b (r s : Fin 8) : |f r * (w-c • f) s| ≤ A*B := by
    rw [abs_mul,← Real.norm_eq_abs,← Real.norm_eq_abs]
    exact mul_le_mul ((norm_le_pi_norm f r).trans hf)
      ((norm_le_pi_norm _ s).trans hw) (norm_nonneg _) ((norm_nonneg _).trans hf)
  rw [e,minor]
  exact (abs_sub _ _).trans (add_le_add (b i j) (b j i))

theorem minor_ne {f w : Species} (hf : f ≠ 0) (hw : ∀ c : ℝ, w ≠ c • f) :
    ∃ i j, minor f w i j ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  change f i ≠ 0 at hi
  apply hw (w i / f i)
  funext j
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi]
  unfold minor at h
  linarith only [h i j]

def WholeVariation (k : Nine.Rates) (m E R : ℝ) (S : Set Species)
    (y w : ℝ → Species) : Prop :=
  (∃ B : ℝ, ∀ t, ∃ c : ℝ, ‖w t - c • velocity k m E R (y t)‖ ≤ B) ∧
  (∃ D : ℝ, ∀ t i j, |minor (velocity k m E R (y t)) (w t) i j| ≤ D) ∧
  ∀ t, y t ∈ S ∧ HasDerivAt y (velocity k m E R (y t)) t ∧
    HasDerivAt w (fderiv ℝ (velocity k m E R) (y t) (w t)) t ∧
    envzCons (w t) = 0 ∧ ∃ i j, minor (velocity k m E R (y t)) (w t) i j ≠ 0

theorem transverse (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    (stable : ∀ n > m, Robust.good (k,n,E,R)) :
    ∃ y w, WholeVariation k m E R S y w := by
  obtain ⟨q⟩ := model k E R (region_compact m E R)
  obtain ⟨x,v,τ,a⟩ := q.normal hk hm he hr h no stable
  have hx := (a.2 0).1
  have p := q.physical hm h hx
  have cv : Continuous (velocity k m E R) :=
    (smooth k E R).continuous.snd.comp (f := fun x : Species => (m,x))
      (continuous_const.prodMk continuous_id)
  obtain ⟨A,ha⟩ := h.1.compact.exists_bound_of_continuousOn cv.continuousOn
  obtain ⟨B,hb⟩ := q.phase_bound hm h a
  refine ⟨fun t => q.move t (x 0),fun t => q.push t (x 0) (v 0),⟨B,hb⟩,
    ⟨A*B+A*B,fun t => ?_⟩,fun t => ⟨(p t).1,(p t).2,q.push_deriv hm h hx t _,
      q.preserve hk hm he hr h no hx (q.class_tangent hk hm he hr h no a 0) t,
      minor_ne (no _ (p t).1) (q.phase_nonzero hm h a t)⟩⟩
  obtain ⟨c,e⟩ := hb t
  exact minor_bound (ha _ (p t).1) e

#print axioms transverse
end
end GlobalEnvZ.Variation
