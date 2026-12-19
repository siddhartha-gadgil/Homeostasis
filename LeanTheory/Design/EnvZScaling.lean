/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZOptimum
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Smooth coordinates for the balanced-growth threshold -/
@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth
open scoped ContDiff

variable {k : Fin 11 → ℝ} {m y z E I t e d : ℝ}

def Y (k : Fin 11 → ℝ) := envzACRValue k
def Q (k : Fin 11 → ℝ) (m : ℝ) := H k m*(g k m*(k 10+m)-m*J k m)
def R (k : Fin 11 → ℝ) (m : ℝ) :=
  J k m*(1-k 0/(k 3+k 4)) +
    H k m*Y k*(J k m-1-(k 10+m)/k 7+k 10/(k 9+k 10))

theorem Y_pos (hk : ∀ i, 0 < k i) : 0 < Y k := by
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4
  have := hk 8; have := hk 9; have := hk 10
  unfold Y envzACRValue
  positivity

theorem Q_pos (hk : ∀ i, 0 < k i) : 0 < Q k 0 := by
  have := hk 8; have := hk 9; have := hk 10
  simp only [Q,H,g,zero_div,add_zero,zero_mul,sub_zero,one_mul]
  positivity

theorem D_exact (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (y : ℝ) :
    D k m y = Q k m*(Y k-y)+m*R k m := by
  have := hk 1; have := hk 3; have := hk 4; have := hk 7
  have := hk 8; have := hk 9; have := hk 10
  have j : J k m*(k 0+m) = J k 0*k 0+m*J k m*(1-k 0/(k 3+k 4)) := by
    unfold J
    simp only [add_zero]
    field_simp
    ring
  have h : H k 0 = H k m*(1+m/(k 9+k 10)) := by
    unfold H
    simp only [add_zero]
    field_simp
  have w : J k 0*k 0 = H k 0*k 10*Y k := by
    unfold J H Y envzACRValue
    simp only [add_zero]
    field_simp
  unfold D Q R g
  rw [j,w,h]
  ring

def out (k : Fin 11 → ℝ) (t e : ℝ) := Y k-t*e
def denom (k : Fin 11 → ℝ) (t e : ℝ) := Q k (t^2)*e+t*R k (t^2)
def scaledF (k : Fin 11 → ℝ) (t e : ℝ) := out k t e / denom k t e
def scaledA (k : Fin 11 → ℝ) (t e : ℝ) :=
  (H k (t^2)+b k (t^2))*out k t e*scaledF k t e
def scaledB (k : Fin 11 → ℝ) (t e : ℝ) :=
  n k (t^2)*(b k (t^2)*g k (t^2)*scaledF k t e+t/k 7)
def scaledC (k : Fin 11 → ℝ) (t e : ℝ) :=
  t*out k t e/k 7+g k (t^2)*scaledA k t e+n k (t^2)*b k (t^2)*scaledF k t e
def W (k : Fin 11 → ℝ) (t e : ℝ) := U k (t^2)+V k (t^2)*out k t e
def gap (k : Fin 11 → ℝ) (E t e : ℝ) :=
  E - (W k t e*(t*scaledF k t e)*g k (t^2)+t^2*out k t e/k 7)
def ratio (k : Fin 11 → ℝ) (E t e : ℝ) :=
  (out k t e+W k t e*(t*scaledF k t e))/gap k E t e
def profile (k : Fin 11 → ℝ) (E t e : ℝ) :=
  e * cost (scaledA k t e) (scaledB k t e) (scaledC k t e) (ratio k E t e)

theorem scale_D (hk : ∀ i, 0 < k i) (t e : ℝ) :
    D k (t^2) (out k t e) = t*denom k t e := by
  rw [D_exact hk (sq_nonneg t)]
  unfold out denom
  ring

theorem scale_f (hk : ∀ i, 0 < k i) (ht : 0 < t) (e : ℝ) :
    f k (t^2) (out k t e) = t*scaledF k t e := by
  rw [f,scale_D hk,scaledF]
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem scale_cost (hk : ∀ i, 0 < k i) (ht : 0 < t) (e s : ℝ) :
    regulator k (t^2) (out k t e) s =
      out k t e + t*cost (scaledA k t e) (scaledB k t e) (scaledC k t e) s := by
  unfold regulator cost cc cb ca scaledC scaledB scaledA
  rw [scale_f hk ht]
  simp only [div_eq_mul_inv]
  ring

def K (k : Fin 11 → ℝ) (E : ℝ) :=
  Y k*(E+Y k)*(1/k 7+1/k 10+(k 6+k 7)/(k 5*k 7*E))

theorem profile_zero (hk : ∀ i, 0 < k i) (hE : 0 < E) (he : 0 < e) :
    profile k E 0 e = K k E := by
  have := Y_pos hk
  have := hk 5; have := hk 7; have := hk 10
  have hh : 0 < H k 0 := by
    have := hk 8; have := hk 9
    unfold H
    positivity
  unfold profile cost ratio gap scaledC scaledB scaledA scaledF denom out K
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero, sub_zero, mul_zero, zero_div, Q, g, b, n, one_mul]
  field_simp
  ring


theorem scale_solution (hk : ∀ i, 0 < k i) (ht : 0 < t) (he : 0 < e)
    (hy : 0 < out k t e) (hq : 0 < denom k t e) (hg : 0 < gap k E t e)
    (hp : e * (d + e) = profile k E t e) :
    Achieves k (t^2) E (Y k+t*d) (out k t e) := by
  have hm : 0 < t^2 := by positivity
  have hd : 0 < D k (t^2) (out k t e) := by rw [scale_D hk]; positivity
  have hw : 0 < W k t e := by
    obtain ⟨_,_,_,_,_,hu,hv⟩ := coefficients hk hm
    unfold W
    positivity
  have hf : 0 < scaledF k t e := div_pos hy hq
  have hs : 0 < ratio k E t e := by unfold ratio; positivity
  rw [achieves_iff hk hm]
  refine ⟨hy,hd,_,hs,?_,?_⟩
  · rw [enzyme_split]
    have hgap : E-base k (t^2) (out k t e) = gap k E t e := by
      unfold base
      rw [scale_f hk ht]
      rfl
    have hr : ratio k E t e = weight k (t^2) (out k t e)/gap k E t e := by
      unfold weight
      rw [scale_f hk ht]
      rfl
    have hmul := (eq_div_iff hg.ne').mp hr
    rw [← hmul,mul_div_cancel_left₀ _ hs.ne']
    linarith
  · rw [scale_cost hk ht]
    unfold profile at hp
    rw [← mul_left_cancel₀ he.ne' hp, out]
    ring

theorem K_pos (hk : ∀ i, 0 < k i) (hE : 0 < E) : 0 < K k E := by
  have := hk 5; have := hk 6; have := hk 7; have := hk 10
  have := Y_pos hk
  unfold K
  positivity

/-- Scalar implicit equation with general Banach parameters. -/
theorem implicit_scalar {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : X × ℝ → ℝ} {x : X} {a b : ℝ} (hf : ContDiffAt ℝ 2 F (x, a))
    (h0 : F (x, a) = 0) (hd : HasDerivAt (fun r => F (x, r)) b a) (hb : b ≠ 0) :
    ∃ ψ : X → ℝ, ψ x = a ∧ ContDiffAt ℝ 2 ψ x ∧ ∀ᶠ u in 𝓝 x, F (u, ψ u) = 0 := by
  have hn : (2 : ℕ∞ω) ≠ 0 := by norm_num
  have hp := ((hf.differentiableAt hn).hasFDerivAt.comp a
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x a)).hasDerivAt
  have he := hp.unique hd
  have hi : (fderiv ℝ F (x,a) ∘L ContinuousLinearMap.inr ℝ X ℝ).IsInvertible := by
    let L : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun r => b*r
        invFun := fun r => r/b
        map_add' := fun _ _ => by ring
        map_smul' := fun _ _ => by simp; ring
        left_inv := fun _ => by field_simp
        right_inv := fun _ => by field_simp }
    refine ⟨L,ContinuousLinearMap.ext_ring ?_⟩
    exact (mul_one b).trans he.symm
  refine ⟨hf.implicitFunction hn hi, hf.implicitFunction_apply_self hn hi,
    hf.contDiffAt_implicitFunction hn hi,?_⟩
  exact (hf.eventually_apply_implicitFunction hn hi).mono fun _ hu => hu.trans h0


theorem denom_zero (hk : ∀ i, 0 < k i) (he : 0 < e) :
    0 < denom k 0 e := by
  simpa [denom] using mul_pos (Q_pos hk) he

theorem smooth_data (hk : ∀ i, 0 < k i) (hE : 0 < E) (he : 0 < e) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => denom k p.1 p.2) (0,e) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => gap k E p.1 p.2) (0,e) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => scaledA k p.1 p.2) (0,e) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => scaledB k p.1 p.2) (0,e) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => scaledC k p.1 p.2) (0,e) ∧
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => profile k E p.1 p.2) (0,e) := by
  have := hk 1; have := hk 3; have := hk 4; have := hk 5; have := hk 7
  have := hk 9; have := hk 10
  have hH : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => H k (p.1^2)) (0,e) := by
    unfold H; fun_prop (disch := positivity)
  have hJ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => J k (p.1^2)) (0,e) := by
    unfold J; fun_prop (disch := positivity)
  have hb : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => b k (p.1^2)) (0,e) := by
    unfold b; fun_prop
  have hw : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => W k p.1 p.2) (0,e) := by
    unfold W U V out; fun_prop (disch := positivity)
  have hd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => denom k p.1 p.2) (0,e) := by
    unfold denom R Q g; fun_prop
  have hf : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => scaledF k p.1 p.2) (0,e) := by
    unfold scaledF out; fun_prop (disch := exact (denom_zero hk he).ne')
  have hg : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => gap k E p.1 p.2) (0,e) := by
    unfold gap g out; fun_prop
  have hr : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => ratio k E p.1 p.2) (0,e) := by
    unfold ratio out; fun_prop (disch := simpa [gap] using hE.ne')
  have ha : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => scaledA k p.1 p.2) (0,e) := by
    unfold scaledA out; fun_prop
  have hB : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => scaledB k p.1 p.2) (0,e) := by
    unfold scaledB n g; fun_prop
  have hc : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => scaledC k p.1 p.2) (0,e) := by
    unfold scaledC n g out; fun_prop
  refine ⟨hd,hg,ha,hB,hc,?_⟩
  have hn : ratio k E 0 e ≠ 0 := by simpa [ratio,gap,out] using (div_pos (Y_pos hk) hE).ne'
  unfold profile cost
  fun_prop (disch := exact hn)


def root (K d : ℝ) := (Real.sqrt (d^2+4*K)-d)/2

theorem root_spec {L : ℝ} (hL : 0 < L) (d : ℝ) :
    0 < root L d ∧ root L d*(d+root L d) = L ∧ 0 < d+2*root L d := by
  have h : 0 < d^2+4*L := by positivity
  have hs := Real.sq_sqrt h.le
  have hp := Real.sqrt_pos.mpr h
  unfold root
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · linarith
  · linarith

/-- Nondegenerate threshold unfolding. The exact scalar residual need only be
smooth and constant along the zero-dilution slice near the positive root. -/
theorem scaled_branch {P : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : ContDiffAt ℝ 2 P (0, root L d))
    (hp : ∀ r, 0 < r → P (0, r) = L) :
    ∃ ψ : ℝ × ℝ → ℝ, ψ (0,d) = root L d ∧ ContDiffAt ℝ 2 ψ (0,d) ∧
      ∀ᶠ p in 𝓝 ((0,d) : ℝ × ℝ), 0 < ψ p ∧
        ψ p*(p.2+ψ p) = P (p.1,ψ p) := by
  let a := root L d
  obtain ⟨ha,he,hb⟩ := root_spec hL d
  let G := fun p : (ℝ × ℝ) × ℝ => p.2*(p.1.2+p.2)-P (p.1.1,p.2)
  have hg : ContDiffAt ℝ 2 G ((0,d),a) := by
    exact ContDiffAt.sub (by fun_prop)
      (hc.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) _ (by fun_prop))
  have h0 : G ((0,d),a) = 0 := sub_eq_zero.mpr (he.trans (hp _ ha).symm)
  have hd : HasDerivAt (fun r => G ((0,d),r)) (d+2*a) a := by
    have aux : HasDerivAt (fun r => r*(d+r)-L) (d+2*a) a := by
      convert (((hasDerivAt_id' a).mul ((hasDerivAt_id' a).const_add d)).sub_const L) using 1
      ring
    apply aux.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ha] with r hr
    exact congrArg (_ - ·) (hp r hr)
  obtain ⟨ψ,hψ,hcψ,hs⟩ := implicit_scalar hg h0 hd hb.ne'
  refine ⟨ψ,hψ,hcψ,?_⟩
  have hpos : 0 < ψ (0,d) := hψ.symm ▸ ha
  filter_upwards [hs,hcψ.continuousAt.eventually (lt_mem_nhds hpos)] with p h h'
  exact ⟨h',sub_eq_zero.mp h⟩

theorem transition (hk : ∀ i, 0 < k i) (hE : 0 < E) (d : ℝ) :
    ∃ ψ : ℝ × ℝ → ℝ, ψ (0,d) = root (K k E) d ∧ ContDiffAt ℝ 2 ψ (0,d) ∧
      ∀ᶠ p in 𝓝 ((0,d) : ℝ × ℝ),
        (p.1 = 0 → ψ p = root (K k E) p.2) ∧
        (0 < p.1 → Achieves k (p.1^2) E (Y k+p.1*p.2) (out k p.1 (ψ p))) := by
  have hK := K_pos hk hE
  obtain ⟨he,_,_⟩ := root_spec hK d
  obtain ⟨hd,hg,_,_,_,hc⟩ := smooth_data hk hE he
  obtain ⟨ψ,hψ,hcψ,hs⟩ := scaled_branch (d := d) hK hc (fun _ => profile_zero hk hE)
  refine ⟨ψ,hψ,hcψ,?_⟩
  have ht : Tendsto (fun p : ℝ × ℝ => (p.1,ψ p)) (𝓝 (0,d)) (𝓝 (0,root (K k E) d)) := by
    rw [← hψ]
    exact continuousAt_fst.prodMk_nhds hcψ.continuousAt
  have hy : ContinuousAt (fun p : ℝ × ℝ => out k p.1 p.2) (0,root (K k E) d) := by
    unfold out; fun_prop
  have h1 : 0 < out k 0 (root (K k E) d) := by simpa [out] using Y_pos hk
  have h2 : 0 < gap k E 0 (root (K k E) d) := by simpa [gap] using hE
  filter_upwards [hs, ht.eventually (hy.eventually (lt_mem_nhds h1)),
    ht.eventually (hd.continuousAt.eventually (lt_mem_nhds (denom_zero hk he))),
    ht.eventually (hg.continuousAt.eventually (lt_mem_nhds h2))] with p h hy' hd' hg'
  obtain ⟨ha,hb⟩ := h
  constructor
  · intro h0
    change ψ p*(p.2+ψ p) = profile k E p.1 (ψ p) at hb
    rw [h0,profile_zero hk hE ha] at hb
    obtain ⟨hr,hr',_⟩ := root_spec hK p.2
    have hp : 0 < p.2+ψ p := pos_of_mul_pos_right (hb.symm ▸ hK) ha.le
    apply mul_right_cancel₀ (show p.2+ψ p+root (K k E) p.2 ≠ 0 from (add_pos hp hr).ne')
    linarith
  · intro hp
    exact scale_solution hk hp ha hy' hd' hg' hb

end LeanTheory.CRN.Design.Growth
