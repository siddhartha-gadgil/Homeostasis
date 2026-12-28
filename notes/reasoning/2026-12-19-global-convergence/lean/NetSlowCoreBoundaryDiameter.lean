import NetSlowCoreBoundaryLoss
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem rescale (g : Species →L[ℝ] ℝ) (x y d : Species)
    (hd : envzCons d = 0) (hn : d ≠ 0)
    (h : ∀ u ∈ unit, g (touch u (secantField k x y u)) < 0) :
    g (touch d (secantField k x y d)) < 0 := by
  obtain ⟨a,pa,nd,td⟩ := Critical.normalize d hn hd
  have b := h (a • d) ⟨by simpa using nd,td⟩
  have e : secantField k x y (a • d) = a • secantField k x y d := by
    funext i
    fin_cases i <;> norm_num [secantField] <;> ring
  have f (w : Species) : touch (a • d) (a • w) = a • touch d w := by
    funext i
    simp only [touch,Pi.smul_apply,smul_eq_mul,show a*d i < 0 ↔ d i < 0 from ⟨fun h => neg_of_mul_neg_right h pa.le,mul_neg_of_pos_of_neg pa⟩]
    split <;> ring
  rw [e,f,map_smul,smul_eq_mul] at b
  exact neg_of_mul_neg_right b pa.le

theorem single (hk : ∀ i, 0 < k i) (p : Gauge k E R)
    {j : Nine.Rates} {F H : ℝ} (hm : 0 ≤ m) (hS : Critical.Core j m F H S)
    (strict : ∀ x ∈ S, ∀ y ∈ S, ∀ d ∈ unit,
      p.L (touch d (secantField j x y d)) < 0) : S.Subsingleton := by
  intro u hu v hv
  by_contra hne
  let f := fun z : Species × Species => p.L (mag (z.1 - z.2))
  have hf : Continuous f := by unfold f mag; fun_prop
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmax⟩ := (hS.compact.prod hS.compact).exists_isMaxOn
    ⟨(u,v),hu,hv⟩ hf.continuousOn
  have ht (a b : Species) (ha : a ∈ S) (hb : b ∈ S) : envzCons (a-b) = 0 := by
    rw [map_sub,hS.totals _ ha,hS.totals _ hb,sub_self]
  have hp : 0 < p.L (mag (x-y)) :=
    (half_pos (mag_pos hk _ (ht u v hu hv) (sub_ne_zero.mpr hne))).trans_le
      ((p.bounds (mag (u-v)) (fun _ => abs_nonneg _)).1.trans (hmax (a := (u,v)) ⟨hu,hv⟩))
  have hn : x-y ≠ 0 := by
    intro h
    rw [h,show mag 0 = 0 by ext; simp [mag],map_zero] at hp
    exact lt_irrefl _ hp
  have hlt := rescale (k := j) p.L x y _ (ht x y hx hy) hn (strict x hx y hy)
  obtain ⟨g,hg,hg',dg⟩ := hS.lift x hx
  obtain ⟨l,hl,hl',dl⟩ := hS.lift y hy
  have he : IsLocalMax (fun t => p.L (touch (x-y) (g t - l t))) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg,hl,touch_self]
    apply le_trans _ (show p.L (mag (g t-l t)) ≤ p.L (mag (x-y)) from
      hmax (a := (g t,l t)) ⟨hg' t,hl' t⟩)
    exact p.mono fun i _ _ => touch_le _ _ i
  have hd : HasDerivAt (fun t => touch (x-y) (g t - l t))
      (touch (x-y) (velocity j m F H x - velocity j m F H y)) 0 := by
    have h := (dg 0).sub (dl 0)
    rw [hg,hl] at h
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hh : x i - y i < 0
    · simpa only [touch,hh,↓reduceIte,Pi.sub_apply] using! (hasDerivAt_pi.mp h i).neg
    · simpa only [touch,hh,↓reduceIte,Pi.sub_apply] using hasDerivAt_pi.mp h i
  have hz := he.hasDerivAt_eq_zero (p.L.hasFDerivAt.comp_hasDerivAt 0 hd)
  have hs (d e : Species) : touch d (e - m • d) = touch d e - m • mag d := by
    rw [← touch_self d]
    funext i
    simp only [touch,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [secant_eq,hs,map_sub,map_smul,smul_eq_mul] at hz
  linarith only [hz,hlt,mul_nonneg hm hp.le]

#print axioms single
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
