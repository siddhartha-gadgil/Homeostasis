/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module
public import LeanTheory.Design.EnvZBoxes

/-! # Free and complexed output across the dilution threshold -/
@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth.Boxes
variable {k : Rates} {E e d t : ℝ}

def share (k : Rates) (E : ℝ) :=
  1 / (k 10 * (1/k 7+1/k 10+(k 6+k 7)/(k 5*k 7*E)))

theorem share_bounds (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    0 < share k E ∧ share k E < 1 := by
  have := hk 5; have := hk 6; have := hk 7; have := hk 10
  unfold share
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  rw [mul_add,mul_add,mul_one_div_cancel (hk 10).ne']
  have h : 0 < k 10 * (1/k 7) := by positivity
  linarith [show 0 < k 10 * ((k 6+k 7)/(k 5*k 7*E)) by positivity]

def boundScale (k : Rates) (E t e : ℝ) :=
  H k (t ^ 2) * (scaledF k t e * (1/ratio k E t e + g k (t ^ 2))) * out k t e

theorem bound_zero (hk : ∀ i, 0 < k i) (hE : 0 < E) (d : ℝ) :
    boundScale k E 0 (root (K k E) d) = share k E * (d+root (K k E) d) := by
  obtain ⟨hr,hq,_⟩ := root_spec (K_pos hk hE) d
  have hy := Y_pos hk
  have := hk 5; have := hk 6; have := hk 7; have := hk 8; have := hk 9; have := hk 10
  have hh : 0 < H k 0 := by unfold H; positivity
  rw [show d+root (K k E) d = K k E/root (K k E) d by
    apply (eq_div_iff hr.ne').mpr; rw [mul_comm]; exact hq]
  generalize root (K k E) d = r at *
  unfold boundScale scaledF ratio gap denom out share K
  norm_num [Q,g]
  field_simp

theorem bound_state (hk : ∀ i, 0 < k i) (ht : 0 < t)
    (ha : Achieves k (t ^ 2) E (Y k + t * d) (out k t e)) :
    ∃ x, PositiveSteady k (t ^ 2) E (Y k + t * d) x ∧ x 6 = out k t e ∧
      x 7 = t * boundScale k E t e := by
  have hm : 0 < t ^ 2 := by positivity
  obtain ⟨hy,hd,s,hs,he,hi⟩ := (achieves_iff hk hm).mp ha
  refine ⟨_,(totals hk hm hy hs hd).mpr ⟨he,hi⟩,rfl,?_⟩
  have hw : 0 < weight k (t ^ 2) (out k t e) := by
    obtain ⟨_,_,_,_,_,hu,hv⟩ := coefficients hk hm
    unfold weight f
    positivity
  rw [enzyme_split] at he
  have hr : ratio k E t e = s := by
    have hgap : gap k E t e = weight k (t ^ 2) (out k t e)/s := by
      have h : E-base k (t ^ 2) (out k t e) = gap k E t e := by
        unfold base; rw [scale_f hk ht]; rfl
      linarith
    have h : ratio k E t e = weight k (t ^ 2) (out k t e)/gap k E t e := by
      unfold weight; rw [scale_f hk ht]; rfl
    rw [h,hgap]; field_simp
  change H k (t ^ 2)*adp k (t ^ 2) (out k t e) s*out k t e = _
  unfold adp boundScale
  rw [hr,scale_f hk ht]
  ring

theorem smooth_bound (d : ℝ) (hk : ∀ i, 0 < k i) (hE : 0 < E) (he : 0 < e) :
    ContDiffAt ℝ 2 (fun p : Args => boundScale p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,d,k,E),e) := by
  have := hk 1; have := hk 3; have := hk 4; have := hk 5; have := hk 7
  have := hk 9; have := hk 10
  have := hk 8
  have hY : ContDiffAt ℝ 2 (fun p : Args => Y p.1.2.2.1) ((0,d,k,E),e) := by
    unfold Y envzACRValue
    fun_prop (disch := positivity)
  have hH : ContDiffAt ℝ 2 (fun p : Args => H p.1.2.2.1 (p.1.1^2)) ((0,d,k,E),e) := by
    unfold H; fun_prop (disch := positivity)
  have hJ : ContDiffAt ℝ 2 (fun p : Args => J p.1.2.2.1 (p.1.1^2)) ((0,d,k,E),e) := by
    unfold J; fun_prop (disch := positivity)
  have hb : ContDiffAt ℝ 2 (fun p : Args => b p.1.2.2.1 (p.1.1^2)) ((0,d,k,E),e) := by
    unfold b; fun_prop (disch := positivity)
  have hw : ContDiffAt ℝ 2 (fun p : Args => W p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold W U V out; fun_prop (disch := positivity)
  have hd : ContDiffAt ℝ 2 (fun p : Args => denom p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold denom R Q g; fun_prop (disch := positivity)
  have hf : ContDiffAt ℝ 2 (fun p : Args => scaledF p.1.2.2.1 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold scaledF out; fun_prop (disch := exact (denom_zero hk he).ne')
  have hg : ContDiffAt ℝ 2 (fun p : Args => gap p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold gap g out; fun_prop (disch := positivity)
  have hr : ContDiffAt ℝ 2 (fun p : Args => ratio p.1.2.2.1 p.1.2.2.2 p.1.1 p.2) ((0,d,k,E),e) := by
    unfold ratio out; fun_prop (disch := simpa [gap] using hE.ne')
  have hn : ratio k E 0 e ≠ 0 := by simpa [ratio,gap,out] using (div_pos (Y_pos hk) hE).ne'
  unfold boundScale g out
  fun_prop (disch := first | exact hn | positivity)

def Assay (k : Rates) (E C t d : ℝ) : Prop :=
  ∃ x, PositiveSteady k (t ^ 2) E (Y k + t * d) x ∧
    |x 7 - t*share k E*(d+root (K k E) d)| ≤ C*t ^ 2 ∧
    |Y k + t * d-(x 6+x 7)-t*(1-share k E)*(d+root (K k E) d)| ≤ C*t ^ 2

theorem assay_local (hk : ∀ i, 0 < k i) (hE : 0 < E) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 ((0,d,k,E) : Domain), 0 < p.1 →
      Assay p.2.2.1 p.2.2.2 C p.1 p.2.1 := by
  obtain ⟨ψ,hc,hψ⟩ := branch hk hE d
  let β := fun p : Domain => boundScale p.2.2.1 p.2.2.2 p.1 (ψ p)
  have hr : 0 < ψ (0,d,k,E) := by
    rw [show ψ (0,d,k,E) = root (K k E) d from hψ.self_of_nhds.1 rfl]
    exact (root_spec (K_pos hk hE) d).1
  have hβ : ContDiffAt ℝ 2 β (0,d,k,E) :=
    ContDiffAt.comp (g := fun p : Args => boundScale p.1.2.2.1 p.1.2.2.2 p.1.1 p.2)
      (f := fun p : Domain => (p,ψ p)) (0,d,k,E) (smooth_bound d hk hE hr) (contDiffAt_id.prodMk hc)
  obtain ⟨B,hB,hb⟩ := local_control hβ
  obtain ⟨C,hC,hc'⟩ := local_control hc
  have hp : Tendsto (fun p : Domain => ((0:ℝ),p.2)) (𝓝 (0,d,k,E)) (𝓝 (0,d,k,E)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [nearby hk hE d,hb,hc',hψ,hp.eventually hψ] with p hv hb' hc'' ha h0
  obtain ⟨t,u,k',E'⟩ := p
  obtain ⟨hk',hE'⟩ := hv
  intro ht
  change 0 < t at ht
  obtain ⟨x,hx,hy,hh⟩ := bound_state hk' ht (ha.2 ht)
  have hz : ψ (0,u,k',E') = root (K k' E') u := h0.1 rfl
  have hb0 : β (0,u,k',E') = share k' E' * (u+root (K k' E') u) := by
    unfold β; dsimp; rw [hz,bound_zero hk' hE']
  have aux (w : Domain → ℝ) (L : ℝ)
      (h : |w (t,u,k',E')-w (0,u,k',E')| ≤ L*|t|) :
      |t*(w (t,u,k',E')-w (0,u,k',E'))| ≤ L*t ^ 2 := by
    rw [abs_mul,abs_of_pos ht]
    rw [abs_of_pos ht] at h
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  have bnd := aux β B hb'.1
  have free := aux ψ C hc''.1
  rw [hz] at free
  rw [hb0] at bnd
  change x 7 = t*β (t,u,k',E') at hh
  change x 6 = Y k'-t*ψ (t,u,k',E') at hy
  refine ⟨x,hx,?_,?_⟩ <;> rw [hh]
  · rw [abs_le] at bnd ⊢
    constructor <;> linarith [mul_nonneg hC (sq_nonneg t)]
  · rw [hy]
    rw [abs_le] at bnd free ⊢
    constructor <;> linarith

theorem compact_assay {S : Set Params} (hs : IsCompact S) (hv : ∀ p ∈ S, valid p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ p ∈ S,
      Assay p.2.1 p.2.2 C t p.1 := by
  refine uniformize (X := Params) (P := fun C t p => Assay p.2.1 p.2.2 C t p.1) hs ?_ ?_
  · rintro C B t p h _ ⟨x,hx,h1,h2⟩
    have le := mul_le_mul_of_nonneg_right h (sq_nonneg t)
    exact ⟨x,hx,h1.trans le,h2.trans le⟩
  · exact fun p h => assay_local (hv p h).1 (hv p h).2 p.1

end LeanTheory.CRN.Design.Growth.Boxes
