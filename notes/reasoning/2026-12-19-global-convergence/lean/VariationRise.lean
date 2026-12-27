import VariationGauge
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding

theorem vanishes {y : ℝ → Bundle} (v : Species) (h : ∀ t, (y t).2 v = 0)
    (d : HasDerivAt y (coupled k m E R (y 0)) 0) : action k m E R (y 0) v = 0 := by
  have a := (ContinuousLinearMap.snd ℝ Species (Covector Species)).hasFDerivAt.comp_hasDerivAt 0 d
  have b := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 a
  have eq : (fun t => (y t).2 v) = fun _ => (0:ℝ) := funext h
  have z : HasDerivAt (fun t => (y t).2 v) (-(y 0).2
    (fderiv ℝ (velocity k m E R) (y 0).1 v)) 0 := b
  rw [eq] at z
  rw [action,h 0,mul_zero,add_zero]
  exact neg_eq_zero.mp (z.unique (hasDerivAt_const _ _))

theorem rise {y : ℝ → Bundle} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (d : HasDerivAt y (coupled k m E R (y 0)) 0)
    (pos : ∀ i, 0 < (y 0).1 i) (tr : (y 0).2 (C-U) = 0)
    (link : action k m E R (y 0) (Z-U) = 0) (p : 0 < gauge k (y 0).2) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), gauge k (y 0).2 < gauge k (y s).2 := by
  obtain ⟨v,hv,e⟩ := attains k (y 0).2
  have neg := dissipate hk pos tr link hv (fun w hw => (dominates k _ hw).trans e.le)
  have a := (ContinuousLinearMap.snd ℝ Species (Covector Species)).hasFDerivAt.comp_hasDerivAt 0 d
  have b := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 a
  have z : HasDerivAt (fun t => (y t).2 v) (-(y 0).2
    (fderiv ℝ (velocity k m E R) (y 0).1 v)) 0 := b
  rw [e] at p
  unfold action at neg
  have up : 0 < 2 * ((y 0).2 v) * (-(y 0).2 (fderiv ℝ (velocity k m E R) (y 0).1 v)) :=
    by nlinarith [mul_pos hm p]
  have dz := z.pow 2
  norm_num at dz up
  have l := dz.tendsto_slope_zero_right.eventually (lt_mem_nhds (neg_pos.mpr up))
  have ps : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [l,ps] with s hs h
  simp only [zero_add,smul_eq_mul] at hs
  rw [e]
  exact (sub_pos.mp (pos_of_mul_pos_right hs (inv_pos.mpr h).le)).trans_le (dominates k _ hv)

#print axioms rise

theorem gauge_pos (hk : ∀ i, 0 < k i) {u : Bundle} (pos : 0 < u.1 0)
    (tr : u.2 (C-U) = 0) (zu : u.2 (Z-U) = 0)
    (link : action k m E R u (Z-U) = 0) (ne : sensitive u.2) :
    0 < gauge k u.2 := by
  by_contra! h
  have zero (v) (hv : v ∈ probes k) : u.2 v = 0 := by
    simpa using (dominates k u.2 hv).trans h
  have p := zero (P k) (by simp [probes])
  have q := zero (Q k) (by simp [probes])
  have r := zero (W k) (by simp [probes])
  rw [W,map_smul,smul_eq_mul] at r
  have tt := (mul_eq_zero.mp r).resolve_left (div_pos (mul_pos (hk 2) (hk 4)) (hk 3)).ne'
  rw [Q,map_smul,map_sub,tt,sub_zero,smul_eq_mul] at q
  have zz := (mul_eq_zero.mp q).resolve_left (hk 2).ne'
  rw [P,map_smul,map_sub,zz,sub_zero,smul_eq_mul] at p
  have aa := (mul_eq_zero.mp p).resolve_left (hk 1).ne'
  have uu := zu
  rw [map_sub,zz,zero_sub,neg_eq_zero] at uu
  have cc := tr
  rw [map_sub,uu,sub_zero] at cc
  obtain ⟨_,b,_,a,_⟩ := actions (k := k) (m := m) (E := E) (R := R) tr
  have sub : action k m E R u (Z-U) = action k m E R u Z - action k m E R u U := by simp [action]; ring
  rw [sub,a,b,aa,zz,tt,map_sub,aa,sub_zero] at link
  simp only [sub_zero,mul_zero,sub_neg_eq_add,zero_add] at link
  have hh := (mul_eq_zero.mp link).resolve_left (mul_pos (hk 8) pos).ne'
  obtain ⟨v,hv,nz⟩ := ne
  apply nz
  rw [expand hv]
  simp [aa,zz,tt,hh,cc,uu]

end Binding
end
end GlobalEnvZ.Variation
