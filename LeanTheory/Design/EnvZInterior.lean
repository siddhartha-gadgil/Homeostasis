/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSensitivity
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Uniform recovery of robustness in the interior of the ACR region -/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth
variable {k : Fin 11 → ℝ} {m E I y a : ℝ}

def width (k : Fin 11 → ℝ) := U k 0 + V k 0 * Y k
def divisor (k : Fin 11 → ℝ) (m a : ℝ) := a*(Q k m-m*V k m)+m
def freeY (k : Fin 11 → ℝ) (E m a : ℝ) :=
  (a*(J k m*(k 0+m)+m*U k m)-m*E)/divisor k m a
def freeP (k : Fin 11 → ℝ) (E m a : ℝ) :=
  E-(U k m+V k m*freeY k E m a)*a-m*freeY k E m a/k 7
def input (k : Fin 11 → ℝ) (E m a : ℝ) :=
  let y := freeY k E m a
  let c := b k m*a*y+m*y/k 7
  y+H k m*a*y+c+n k m*c/freeP k E m a

theorem interior_achieves (hk : ∀ i, 0 < k i) (hm : 0 < m) (ha : 0 < a)
    (hd : 0 < divisor k m a) (hy : 0 < freeY k E m a) (hp : 0 < freeP k E m a) :
    Achieves k m E (input k E m a) (freeY k E m a) := by
  let y := freeY k E m a
  let p := freeP k E m a
  let h := H k m*a*y
  let c := b k m*a*y+m*y/k 7
  let z := ((k 0+m)*a+m*h)/k 1
  let T := k 2*z/(k 3+k 4+m)
  let r := n k m*c/p
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4; have := hk 7
  obtain ⟨hh,_,_,hb,hn,_,_⟩ := coefficients hk hm
  change 0 < y at hy
  change 0 < p at hp
  have hh' : 0 < h := by unfold h; positivity
  have hc : 0 < c := by unfold c; positivity
  have hz : 0 < z := by unfold z; positivity
  have ht : 0 < T := by unfold T; positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨![a,z,T,p,r,c,y,h],⟨?_,?_⟩,rfl⟩
  · intro i; fin_cases i <;> dsimp <;> positivity
  rw [reduced hk hm hp]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · have eq : y * divisor k m a = a*(J k m*(k 0+m)+m*U k m)-m*E :=
      div_mul_cancel₀ _ hd.ne'
    unfold divisor Q at eq
    change a*D k m y = m*(E-(U k m+V k m*y)*a-m*y/k 7+g k m*y)
    unfold D g
    unfold g at eq
    simp only [div_eq_mul_inv] at eq ⊢
    linear_combination -eq
  · change E = a+z+T+(E-(U k m+V k m*y)*a-m*y/k 7)+c+h
    unfold T z c h U V
    simp only [div_eq_mul_inv]
    ring
  · change y+h+c+r = r+c+y+h
    ring

theorem free_zero (hk : ∀ i, 0 < k i) (E : ℝ) (ha : 0 < a) :
    freeY k E 0 a = Y k := by
  have hq := Q_pos hk
  have eq := D_exact hk le_rfl 0
  simp only [D,zero_mul,mul_zero,add_zero,sub_zero] at eq
  unfold freeY divisor
  simp only [zero_mul,sub_zero,add_zero,eq]
  field_simp

def alpha (k : Fin 11 → ℝ) := (H k 0+b k 0)*Y k
def beta (k : Fin 11 → ℝ) := n k 0*b k 0*Y k

theorem closed_pos (hk : ∀ i, 0 < k i) :
    0 < width k ∧ 0 < alpha k ∧ 0 < beta k := by
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4; have := hk 5
  have := hk 6; have := hk 7; have := hk 8; have := hk 9; have := hk 10
  have := Y_pos hk
  unfold width alpha beta U V b H n
  simp only [zero_mul,zero_div,add_zero]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem input_zero (hk : ∀ i, 0 < k i) (E : ℝ) (ha : 0 < a) :
    input k E 0 a = Y k+alpha k*a+beta k*a/(E-width k*a) := by
  unfold input freeP alpha beta width
  simp only [free_zero hk E ha,zero_mul,add_zero,sub_zero,div_eq_mul_inv]
  ring

theorem interior_base (hk : ∀ i, 0 < k i) (he : 0 < E) (hi : Y k < I) :
    ∃ a, 0 < a ∧ 0 < E-width k*a ∧ input k E 0 a = I := by
  obtain ⟨hw,_,hb⟩ := closed_pos hk
  let P := fun x => (Y k+alpha k*x-I)*(E-width k*x)+beta k*x
  have h0 : P 0 < 0 := by simpa [P] using mul_neg_of_neg_of_pos (sub_neg.mpr hi) he
  have hu : 0 < P (E/width k) := by
    simp only [P,mul_div_cancel₀ _ hw.ne',sub_self,mul_zero,zero_add]
    positivity
  obtain ⟨a,⟨hl,hr⟩,eq⟩ := intermediate_value_Icc (div_pos he hw).le
    (show ContinuousOn P _ by unfold P; fun_prop) ⟨h0.le,hu.le⟩
  have ha := hl.lt_of_ne (by rintro rfl; linarith)
  have ha' := hr.lt_of_ne (by intro h; rw [h] at eq; linarith)
  have hp : 0 < E-width k*a := by linarith [(lt_div_iff₀ hw).mp ha']
  refine ⟨a,ha,hp,?_⟩
  rw [input_zero hk E ha]
  unfold P at eq
  rw [← eq_sub_iff_add_eq', div_eq_iff hp.ne']
  linarith


theorem interior_branch (hk : ∀ i, 0 < k i) (he : 0 < E) (hi : Y k < I) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 ψ (0, I) ∧
      ∀ᶠ p in 𝓝 ((0, I) : ℝ × ℝ), (p.1 = 0 → ψ p = Y k) ∧
        (0 < p.1 → response k p.1 E p.2 = ψ p) := by
  obtain ⟨a,ha,hp,eq⟩ := interior_base hk he hi
  obtain ⟨hw,hal,hb⟩ := closed_pos hk
  have := hk 3; have := hk 4; have := hk 9; have := hk 10
  have hd : 0 < divisor k 0 a := by simpa [divisor] using mul_pos ha (Q_pos hk)
  have hpp : 0 < freeP k E 0 a := by simpa [freeP,free_zero hk E ha,width] using hp
  have hdiv : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => divisor k p.1 p.2) (0,a) := by
    have := hk 1
    unfold divisor Q g J V b H
    fun_prop (disch := simp only [add_zero]; positivity)
  have hy : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => freeY k E p.1 p.2) (0,a) := by
    have := hk 1
    unfold freeY J U
    fun_prop (disch := first | exact hd.ne' | simp only [add_zero]; positivity)
  have hP : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => freeP k E p.1 p.2) (0,a) := by
    unfold freeP U V b H
    fun_prop (disch := simp only [add_zero]; positivity)
  have hinput : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => input k E p.1 p.2) (0,a) := by
    unfold input n b H
    fun_prop (disch := first | exact hpp.ne' | simp only [add_zero]; positivity)
  let F := fun p : (ℝ × ℝ) × ℝ => input k E p.1.1 p.2 - p.1.2
  have hf : ContDiffAt ℝ 2 F ((0,I),a) := by
    unfold F
    refine ContDiffAt.sub ?_ (by fun_prop)
    exact hinput.comp (f := fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) ((0,I),a) (by fun_prop)
  have h0 : F ((0,I),a) = 0 := sub_eq_zero.mpr eq
  have hdr : HasDerivAt (fun r => F ((0,I),r))
      (alpha k+beta k*E/(E-width k*a)^2) a := by
    have hx := hasDerivAt_id' a
    have hr := (((hx.const_mul (alpha k)).const_add (Y k)).add
      ((hx.const_mul (beta k)).div ((hx.const_mul (width k)).const_sub E) hp.ne')).sub_const I
    apply HasDerivAt.congr_of_eventuallyEq _ (f := fun r =>
      Y k+alpha k*r+beta k*r/(E-width k*r)-I)
    swap
    · convert hr using 1
      ring
    · filter_upwards [lt_mem_nhds ha] with r hr'
      exact congrArg (· - I) (input_zero hk E hr')
  obtain ⟨w,hw0,hcw,hsol⟩ := implicit_scalar hf h0 hdr (by positivity)
  let L := fun p : ℝ × ℝ => (p.1,w p)
  have hl : L (0,I) = (0,a) := Prod.ext rfl hw0
  have hcL : ContDiffAt ℝ 2 L (0,I) := contDiffAt_fst.prodMk hcw
  have ht : Tendsto L (𝓝 (0,I)) (𝓝 (0,a)) := hl ▸ hcL.continuousAt
  refine ⟨(fun p : ℝ × ℝ => freeY k E p.1 p.2) ∘ L, ContDiffAt.comp _ ?_ hcL,?_⟩
  · rw [hl]; exact hy
  have hy0 : 0 < freeY k E 0 a := (free_zero hk E ha).symm ▸ Y_pos hk
  filter_upwards [hsol,hcw.continuousAt.eventually (lt_mem_nhds (hw0.symm ▸ ha : 0 < w (0,I))),
    ht.eventually (hdiv.continuousAt.eventually (lt_mem_nhds hd)),
    ht.eventually (hy.continuousAt.eventually (lt_mem_nhds hy0)),
    ht.eventually (hP.continuousAt.eventually (lt_mem_nhds hpp))] with p h hw' hd' hy' hp'
  constructor
  · intro hz
    change freeY k E p.1 (w p) = Y k
    rw [hz,free_zero hk E hw']
  · intro hm
    have sol : input k E p.1 (w p) = p.2 := sub_eq_zero.mp h
    exact response_eq hk hm he (sol ▸ interior_achieves hk hm hw' hd' hy' hp')


def InteriorEstimate (k : Fin 11 → ℝ) (E C m I : ℝ) :=
  |response k m E I - Y k| ≤ C*m ∧
    ∃ v, HasDerivAt (response k m E) v I ∧ |v| ≤ C*m

theorem uniform_interior (hk : ∀ i, 0 < k i) (he : 0 < E)
    {S : Set ℝ} (hs : IsCompact S) (habove : ∀ I ∈ S, Y k < I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∀ I ∈ S, InteriorEstimate k E C m I := by
  refine uniformize hs ?_ ?_
  · rintro C B t d h ht ⟨h1,v,hv,h2⟩
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right h ht.le),v,hv,
      h2.trans (mul_le_mul_of_nonneg_right h ht.le)⟩
  intro I hi
  obtain ⟨ψ,hc,hψ⟩ := interior_branch hk he (habove I hi)
  obtain ⟨C,hC,hb⟩ := local_control hc
  have hp : Tendsto (fun p : ℝ × ℝ => ((0:ℝ),p.2)) (𝓝 (0,I)) (𝓝 (0,I)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  have hs' := hc.eventually (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hs',hp.eventually hs',eventually_eventually_nhds.mpr hψ,
    hp.eventually (eventually_eventually_nhds.mpr hψ)] with p hb' hc' hc0 hnear hnear0
  obtain ⟨t,u⟩ := p
  intro ht
  change 0 < t at ht
  have hslice : (fun r => ψ (0,r)) =ᶠ[𝓝 u] (fun _ => Y k) := by
    have hmap : Tendsto (fun r => ((0:ℝ),r)) (𝓝 u) (𝓝 (0,u)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hmap.eventually hnear0] with r hr
    exact hr.1 rfl
  have hu : partialI ψ (0,u) = 0 :=
    (partial_deriv hc0).unique ((hasDerivAt_const u (Y k)).congr_of_eventuallyEq hslice)
  have hsol : response k t E =ᶠ[𝓝 u] (fun r => ψ (t,r)) := by
    have hmap : Tendsto (fun r => (t,r)) (𝓝 u) (𝓝 (t,u)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hmap.eventually hnear] with r hr
    exact hr.2 ht
  change |ψ (t,u)-ψ (0,u)| ≤ C*|t| ∧ |partialI ψ (t,u)-partialI ψ (0,u)| ≤ C*|t| at hb'
  rw [abs_of_pos ht, hslice.eq_of_nhds,hu,sub_zero] at hb'
  refine ⟨?_,_,(partial_deriv hc').congr_of_eventuallyEq hsol,hb'.2⟩
  change |response k t E u-Y k| ≤ C*t
  rw [hsol.eq_of_nhds]
  exact hb'.1

end LeanTheory.CRN.Design.Growth
