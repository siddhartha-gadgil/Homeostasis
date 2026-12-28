import NetSlowCoreBoundaryRepel
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem moving_alignment (hk : ∀ i, 0 < k i) (he : 0 < E) :
    ∃ U ∈ 𝓝 (corner E (Growth.Y k)), ∀ᶠ l in 𝓝 k,
      ∀ m F R : ℝ, 0 ≤ m → ∀ S : Set Species, Critical.Core l m F R S →
      (∀ x ∈ S, x ∈ U) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Critical.W l y ≤ Critical.W l x → y 0 < x 0 ∧ x 6 < y 6 := by
  obtain ⟨p⟩ := profile_exists hk he
  obtain ⟨δ,pd,axis⟩ := moving_axis hk p
  obtain ⟨U,hu,repel⟩ := moving_repel hk he p pd
  refine ⟨U,hu,?_⟩
  filter_upwards [axis,repel] with l ha hr m F R hm S hS hnear x hx y hy hne hw
  let f := fun z : Species × Species => p.B δ (z.1-z.2) (z.1-z.2)
  have hf : Continuous f := by unfold f Profile.B Critical.pair Critical.W; fun_prop
  have norm (u v : Species) (hu : u ∈ S) (hv : v ∈ S) (h : u ≠ v) :=
    Critical.normalize (u-v) (sub_ne_zero.mpr h) (by rw [map_sub,hS.totals _ hu,hS.totals _ hv,sub_self])
  have hxy : p.B δ (x-y) (x-y) ≤ 0 := by
    by_contra! h
    obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hmax⟩ := (hS.compact.prod hS.compact).exists_isMaxOn
      ⟨(x,y),hx,hy⟩ hf.continuousOn
    have hb : 0 < p.B δ (u-v) (u-v) := h.trans_le (hmax (a := (x,y)) ⟨hx,hy⟩)
    have hn : u ≠ v := by
      rintro rfl
      simp [Profile.B,Critical.pair,Critical.W] at hb
    obtain ⟨a,ha',hd,ht⟩ := norm u v hu hv hn
    have hs := hr u v (hnear u hu) (hnear v hv) _ hd ht
      (by rw [p.scale]; exact mul_nonneg (sq_nonneg _) hb.le)
    have he : secantField l u v (a • (u-v)) = a • secantField l u v (u-v) := by
      funext i
      fin_cases i <;> norm_num [secantField] <;> ring
    rw [he,p.scale] at hs
    obtain ⟨g,hg,hg',dg⟩ := hS.lift u hu
    obtain ⟨w,hl,hl',dl⟩ := hS.lift v hv
    have hlocal : IsLocalMax (fun t => f (g t,w t)) 0 := by
      apply Eventually.of_forall
      intro t
      change f (g t,w t) ≤ f (g 0,w 0)
      rw [hg,hl]
      exact hmax ⟨hg' t,hl' t⟩
    have heq := hlocal.hasDerivAt_eq_zero (p.derivative δ _ _ _ ((dg 0).sub (dl 0)))
    rw [hg,hl,secant_eq,p.diff] at heq
    have hlt := neg_of_mul_neg_right hs (sq_nonneg a)
    linarith only [heq,hlt,mul_nonneg hm hb.le]
  obtain ⟨a,ha',hd,ht⟩ := norm x y hx hy hne
  obtain ⟨h₀,h₆⟩ := ha _ hd ht (by
    rw [p.scale]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hxy)
  have he : Critical.W l (a • (x-y)) = a * (Critical.W l x - Critical.W l y) := by simp [Critical.W]; ring
  have hp : 0 ≤ Critical.W l (a • (x-y)) := he.symm ▸ mul_nonneg ha'.le (sub_nonneg.mpr hw)
  have hu := pos_of_mul_pos_left h₀ hp
  have hv := neg_of_mul_neg_left h₆ hp
  simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at hu hv
  exact ⟨sub_pos.mp (pos_of_mul_pos_right hu ha'.le),
    sub_neg.mp (neg_of_mul_neg_right hv ha'.le)⟩

#print axioms moving_alignment
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
