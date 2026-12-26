import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Decay and rigidity from invariant steps on a convex body -/

namespace GlobalEnvZ.Flow
open Set Filter Topology
open scoped Pointwise
noncomputable section

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {K : Set X}

structure Body (K : Set X) : Prop where
  cv : Convex ℝ K
  neighborhood : K ∈ 𝓝 (0:X)
  compact : IsCompact K

theorem Body.absorbs (b : Body K) : Absorbent ℝ K := absorbent_nhds_zero b.neighborhood

def Safe (K : Set X) (v : X → X) : Prop := ∃ s : ℝ, 0 < s ∧ ∀ x ∈ K, x + s • v x ∈ K

theorem Safe.add (cv : Convex ℝ K) {v w : X → X} (hv : Safe K v) (hw : Safe K w) : Safe K (v+w) := by
  obtain ⟨s,hs,h⟩ := hv
  obtain ⟨t,ht,g⟩ := hw
  have hp := add_pos hs ht
  refine ⟨s*t/(s+t),by positivity,fun x hx => ?_⟩
  have he : t/(s+t)+s/(s+t) = 1 := by rw [← add_div,add_comm t,div_self hp.ne']
  have hi := cv (h x hx) (g x hx)
    (by positivity : 0 ≤ t/(s+t)) (by positivity : 0 ≤ s/(s+t)) he
  refine (show x + _ = (t/(s+t)) • (x + s • v x) + (s/(s+t)) • (x + t • w x) from ?_).symm ▸ hi
  rw [smul_add,smul_add,smul_smul,smul_smul,add_add_add_comm,← add_smul,he,one_smul,
    Pi.add_apply,smul_add,show t/(s+t)*s = s*t/(s+t) by ring,show s/(s+t)*t = s*t/(s+t) by ring]

theorem Safe.scale {v : X → X} {a : ℝ} (hv : Safe K v) (ha : 0 ≤ a) : Safe K (a • v) := by
  obtain ⟨s,hs,h⟩ := hv
  rcases ha.eq_or_lt with he|hp
  · subst a
    exact ⟨1,one_pos,by simp⟩
  refine ⟨s/a,by positivity,fun x hx => ?_⟩
  rw [Pi.smul_apply,smul_smul,div_mul_cancel₀ _ hp.ne']
  exact h x hx

theorem step_bound (bdy : Body K) {v : X → X} (hv : Safe K v)
    (hh : ∀ (a : ℝ) z, v (a • z) = a • v z) (x : X) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, gauge K (x + h • v x) ≤ gauge K x := by
  obtain ⟨s,hs,hv⟩ := hv
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs)] with h hp hlt
  change 0 < h at hp
  apply le_of_forall_gt
  intro r hr
  obtain ⟨b,hb,hbr,y,hy,rfl⟩ := exists_lt_of_gauge_lt bdy.absorbs hr
  rw [hh,smul_comm h,← smul_add]
  apply lt_of_le_of_lt _ hbr
  apply gauge_le_of_mem hb.le
  refine ⟨y + h • v y,?_,rfl⟩
  have ht : h/s ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hs).mpr (le_of_lt hlt)⟩
  have hm := bdy.cv.lineMap_mem hy (hv y hy) ht
  simpa [AffineMap.lineMap_apply_module',smul_smul,div_mul_cancel₀ _ hs.ne',add_comm] using hm


theorem right_bound (bdy : Body K) {f : ℝ → X} {t : ℝ} {v : X → X} (hv : Safe K v)
    (hh : ∀ (a : ℝ) z, v (a • z) = a • v z)
    (hd : HasDerivWithinAt f (v (f t)) (Ici t) t) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ u in 𝓝[>] t, slope (gauge K ∘ f) t u < r := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t by simp)).mp
    (hd.mono Ioi_subset_Ici_self)
  have hg := (continuous_gauge bdy.cv bdy.neighborhood).continuousAt.tendsto.comp
    (hs.sub (tendsto_const_nhds (x := v (f t))))
  rw [sub_self,gauge_zero] at hg
  have ht : Tendsto (fun u => u-t) (𝓝[>] t) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi t) (a := t))).sub
        (tendsto_const_nhds (x := t)))
    · filter_upwards [self_mem_nhdsWithin] with u hu using (show 0 < u-t from sub_pos.mpr hu)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (step_bound bdy hv hh (f t)),
    hg.eventually (gt_mem_nhds hr)] with u hu ha hb
  have hp : 0 < u-t := sub_pos.mpr hu
  change gauge K (slope f t u - v (f t)) < r at hb
  have he : f u = f t + (u-t) • v (f t) + (u-t) • (slope f t u - v (f t)) := by
    rw [smul_sub,sub_smul_slope,vsub_eq_sub]
    abel
  have hi := gauge_add_le bdy.cv bdy.absorbs (f t + (u-t) • v (f t)) ((u-t) • (slope f t u - v (f t)))
  rw [← he,gauge_smul_of_nonneg hp.le,smul_eq_mul] at hi
  rw [slope_def_field,div_lt_iff₀ hp]
  simp only [Function.comp_apply]
  linarith only [hi,ha,mul_lt_mul_of_pos_left hb hp]

theorem nonincrease (bdy : Body K) {f : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ v : X → X, Safe K v ∧ (∀ (c : ℝ) z, v (c • z) = c • v z) ∧
      HasDerivWithinAt f (v (f t)) (Ici t) t) :
    gauge K (f b) ≤ gauge K (f a) := by
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := gauge K ∘ f) (B := fun _ => gauge K (f a)) (B' := fun _ => 0)
    ((continuous_gauge bdy.cv bdy.neighborhood).comp_continuousOn hc) le_rfl continuousOn_const
    (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hab)
  intro t ht r hr
  obtain ⟨v,hv,hh,h⟩ := hd t ht
  exact (right_bound bdy hv hh h r hr).frequently


variable [FiniteDimensional ℝ X]

set_option backward.isDefEq.respectTransparency false in
private theorem support (bdy : Body K) {x : X} (hx : x ≠ 0) :
    ∃ f : X →L[ℝ] ℝ, f x = gauge K x ∧ ∀ z, f z ≤ gauge K z := by
  let g : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (gauge K x) hx
  obtain ⟨φ,hφ,hb⟩ := exists_extension_of_le_sublinear g (gauge K)
    (fun _ hc => gauge_smul_of_nonneg hc.le) (gauge_add_le bdy.cv bdy.absorbs) (by
      rintro ⟨z,hz⟩
      obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [LinearPMap.mkSpanSingleton'_apply]
      simp only [smul_eq_mul,RingHom.id_apply]
      rcases le_total y 0 with h|h
      · exact (mul_nonpos_of_nonpos_of_nonneg h (gauge_nonneg _)).trans (gauge_nonneg _)
      · rw [gauge_smul_of_nonneg h,smul_eq_mul])
  refine ⟨φ.toContinuousLinearMap,?_,hb⟩
  change φ x = _
  rw [← g.domain.coe_mk x (Submodule.mem_span_singleton_self _), hφ,
    LinearPMap.mkSpanSingleton'_apply_self]

theorem rigidity (bdy : Body K) (T : X →L[ℝ] X) (hs : Safe K T) (hinj : Function.Injective T)
    (y : ℝ → X) (hd : HasDerivAt y (T (y 0)) 0)
    (hm : ∀ t, gauge K (y t) ≤ gauge K (y 0)) : y 0 = 0 := by
  by_contra hn
  obtain ⟨f,hf,hb⟩ := support bdy hn
  obtain ⟨s,hp,hk⟩ := hs
  let S := ContinuousLinearMap.id ℝ X + s • T
  have hS (z : X) : gauge K (S z) ≤ gauge K z := by
    apply le_of_forall_gt
    intro r hr
    obtain ⟨b,hb,hbr,w,hw,rfl⟩ := exists_lt_of_gauge_lt bdy.absorbs hr
    change gauge K (S (b • w)) < _
    rw [map_smul]
    exact lt_of_le_of_lt (gauge_le_of_mem hb.le ⟨S w,hk w hw,rfl⟩) hbr
  have hsurj := (LinearMap.injective_iff_surjective (f := T.toLinearMap)).mp hinj
  obtain ⟨w,hw⟩ := hsurj (y 0)
  change T w = y 0 at hw
  have iter (n : ℕ) : ∃ g : X →L[ℝ] ℝ, g (y 0) = gauge K (y 0) ∧
      (∀ z, g z ≤ gauge K z) ∧ g w = f w + n*s*gauge K (y 0) := by
    induction n with
    | zero => exact ⟨f,hf,hb,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg,hl,he⟩ := ih
      have hmax : IsLocalMax (g ∘ y) 0 :=
        Eventually.of_forall fun t => (hl (y t)).trans ((hm t).trans hg.ge)
      have hz : g (T (y 0)) = 0 := hmax.hasDerivAt_eq_zero (g.hasFDerivAt.comp_hasDerivAt 0 hd)
      refine ⟨g.comp S,?_,fun z => (hl (S z)).trans (hS z),?_⟩
      · simp [S,hz,hg]
      · simp [S,hw,he,hg]
        ring
  have hg := (gauge_pos bdy.absorbs (bdy.compact.isVonNBounded ℝ)).mpr hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ((gauge K w - f w)/(s*gauge K (y 0)))
  obtain ⟨g,_,hl,he⟩ := iter n
  linarith only [he,hl w,(div_lt_iff₀ (mul_pos hp hg)).mp hn']


#print axioms rigidity
#print axioms nonincrease
end
end GlobalEnvZ.Flow
