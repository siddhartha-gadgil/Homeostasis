import PolytopeGlobal
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Rigidity at a maximum of the gauge along a two-sided orbit -/

namespace GlobalEnvZ.Ball
open Set Filter Topology
open scoped Pointwise
noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem support {x : X} (hx : x ≠ 0) :
    ∃ f : X →L[ℝ] ℝ, f x = gauge K x ∧ ∀ z, f z ≤ gauge K z := by
  let g : X →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton x (gauge K x) hx
  obtain ⟨φ,hφ,hb⟩ := exists_extension_of_le_sublinear g (gauge K)
    (fun _ hc => gauge_smul_of_nonneg hc.le) (gauge_add_le cv absorbs) (by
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

theorem rigidity (T : X →L[ℝ] X) (hs : Safe T) (hinj : Function.Injective T)
    (y : ℝ → X) (hd : HasDerivAt y (T (y 0)) 0)
    (hm : ∀ t, gauge K (y t) ≤ gauge K (y 0)) : y 0 = 0 := by
  by_contra hn
  obtain ⟨f,hf,hb⟩ := support hn
  obtain ⟨s,hp,hk⟩ := hs
  let S := ContinuousLinearMap.id ℝ X + s • T
  have hS (z : X) : gauge K (S z) ≤ gauge K z := by
    apply le_of_forall_gt
    intro r hr
    obtain ⟨b,hb,hbr,w,hw,rfl⟩ := exists_lt_of_gauge_lt absorbs hr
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
  have hg := (gauge_pos absorbs (compact.isVonNBounded ℝ)).mpr hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ((gauge K w - f w)/(s*gauge K (y 0)))
  obtain ⟨g,_,hl,he⟩ := iter n
  linarith only [he,hl w,(div_lt_iff₀ (mul_pos hp hg)).mp hn']

#print axioms rigidity
end
end GlobalEnvZ.Ball
