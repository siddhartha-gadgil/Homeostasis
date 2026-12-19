/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.Abundance
public import LeanTheory.Design.IDHKP

/-! # Growth in IDHKP–IDH. The precursor supplied matters. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth.IDH

variable (k : Fin 6 → ℝ) (m : ℝ)

/-- J is the active part of total synthesis divided by growth rate. -/
def supply (E I J y : ℝ) :=
  ∃ x : Fin 5 → ℝ, (∀ i, 0 < x i) ∧ x 3 = y ∧
    ∀ i, idhNet.massActionField k x i + m*(![E,I-J,0,J,0] i-x i) = 0

def hit (E I y : ℝ) := supply k m E I 0 y

def h := k 3/(k 4+k 5+m)
def q := (k 5+m)*h k m
def den (y : ℝ) := k 2-q k m*y
def a (y : ℝ) := m*y/den k m y
def W (y : ℝ) := 1+h k m*y
def L (y : ℝ) := 1+2*h k m*y
def N (y : ℝ) := (k 1+k 2+m+m*h k m*y)/k 0
def free (E y : ℝ) := E-W k m y*a k m y
def need (E y : ℝ) := y+L k m y*a k m y+N k m y*a k m y/free k m E y

variable {k m} {E I J y z r c w : ℝ}

theorem pos (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hy : 0 < y) :
    0 < h k m ∧ 0 < q k m ∧ 0 < W k m y ∧ 0 < L k m y ∧ 0 < N k m y := by
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4; have := hk 5
  unfold q W L N h
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem balances (hm : 0 < m) :
    (∀ i, idhNet.massActionField k ![z,r,c,y,w] i +
      m*(![E,I-J,0,J,0] i-(![z,r,c,y,w] i)) = 0) ↔
    (k 4+k 5+m)*w = k 3*c*y ∧ k 0*z*r = (k 1+k 2+m)*c+m*w ∧
    k 2*c+m*J = (k 5+m)*w+m*y ∧ E = z+c+w ∧ I = r+c+y+2*w := by
  rw [idh_field]
  constructor
  · intro H
    have e0 : -k 0*z*r+k 1*c+k 2*c+m*(E-z) = 0 := H 0
    have e1 : -k 0*z*r+k 1*c+k 5*w+m*(I-J-r) = 0 := H 1
    have e2 : k 0*z*r-k 1*c-k 2*c-k 3*c*y+k 4*w+k 5*w+m*(0-c) = 0 := H 2
    have e3 : k 2*c-k 3*c*y+k 4*w+m*(J-y) = 0 := H 3
    have e4 : k 3*c*y-k 4*w-k 5*w+m*(0-w) = 0 := H 4
    refine ⟨by linarith,by linarith,by linarith,?_,?_⟩
    · apply mul_left_cancel₀ hm.ne'; linarith
    · apply mul_left_cancel₀ hm.ne'; linarith
  · rintro ⟨hw,hz,hc,rfl,rfl⟩ i
    fin_cases i <;> simp <;> linarith

theorem extract (hm : 0 < m) (H : supply k m E I J y) :
    0 < y ∧ ∃ z r c w : ℝ, 0 < z ∧ 0 < r ∧ 0 < c ∧ 0 < w ∧
    (k 4+k 5+m)*w = k 3*c*y ∧ k 0*z*r = (k 1+k 2+m)*c+m*w ∧
    k 2*c+m*J = (k 5+m)*w+m*y ∧ E = z+c+w ∧ I = r+c+y+2*w := by
  obtain ⟨x,hx,rfl,hf⟩ := H
  have hvec : x = ![x 0,x 1,x 2,x 3,x 4] := by funext i; fin_cases i <;> rfl
  rw [hvec] at hf
  exact ⟨hx 3,_,_,_,_,hx 0,hx 1,hx 2,hx 4,(balances hm).mp hf⟩

/-- With only active IDH supplied, a positive equilibrium needs more total than
the closed set point. In particular the threshold branch cannot exist. -/
theorem active_only (hk : ∀ i, 0 < k i) (hm : 0 < m) (H : supply k m E I I y) :
    idhACRValue k < y ∧ y < I := by
  obtain ⟨hy,z,r,c,w,hz,hr,hc,hw,h1,h2,h3,h4,h5⟩ := extract hm H
  have := hk 2; have := hk 3; have := hk 4; have := hk 5
  have hlt : k 2*c < k 5*w := by
    rw [h5] at h3
    linarith [mul_pos hm hr,mul_pos hm hc,mul_pos hm hw]
  refine ⟨?_,by linarith⟩
  rw [idhACRValue,div_lt_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith [mul_lt_mul_of_pos_left hlt (show 0 < k 4+k 5 by positivity),
    congrArg (k 5 * ·) h1,show 0 < k 5*m*w by positivity]

theorem assemble (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y) (hc : 0 < c) (hz : 0 < z)
    (hd : den k m y * c = m * y) (he : E = z + W k m y * c)
    (hi : I = y + L k m y * c + N k m y * c / z) : hit k m E I y := by
  obtain ⟨hh,_,_,_,hn⟩ := pos hk hm.le hy
  have := hk 0; have := hk 4; have := hk 5
  refine ⟨![z,N k m y*c/z,c,y,h k m*c*y],?_,rfl,(balances hm).mpr ?_⟩
  · intro i; fin_cases i <;> dsimp <;> positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold h; field_simp
  · unfold N; field_simp
  · unfold den q at hd; linarith
  · unfold W at he; linarith
  · unfold L at hi; linarith

theorem reduce (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    hit k m E I y ↔ 0 < y ∧ 0 < den k m y ∧ 0 < free k m E y ∧ I = need k m E y := by
  constructor
  · intro H
    obtain ⟨hy,z,r,c,w,hz,hr,hc,hw,h1,h2,h3,h4,h5⟩ := extract hm H
    have := hk 0; have := hk 4; have := hk 5
    have eq : w = h k m*c*y := by unfold h; field_simp; linarith
    subst w
    have hd : den k m y*c = m*y := by unfold den q; linarith
    have hp : 0 < den k m y := pos_of_mul_pos_left (hd.symm ▸ mul_pos hm hy) hc.le
    have ha : a k m y = c := by rw [a,← hd,mul_div_cancel_left₀ _ hp.ne']
    have hf : free k m E y = z := by unfold free W; rw [ha,h4]; ring
    have he : N k m y*c/z = r := by unfold N; field_simp; linarith
    refine ⟨hy,hp,hf.symm ▸ hz,?_⟩
    rw [need,ha,hf,he,h5,L]
    ring
  · rintro ⟨hy,hd,hf,hi⟩
    have ha : 0 < a k m y := div_pos (mul_pos hm hy) hd
    exact assemble hk hm hy ha hf (mul_div_cancel₀ _ hd.ne') (sub_add_cancel _ _).symm hi


theorem more_enzyme (hk : ∀ i, 0 < k i) (hm : 0 < m)
    {F u : ℝ} (hy : hit k m E I y) (hu : hit k m F I u) (hle : y ≤ u) : E ≤ F := by
  obtain ⟨hy,hd,hf,h1⟩ := (reduce hk hm).mp hy
  obtain ⟨hu,hd',hf',h2⟩ := (reduce hk hm).mp hu
  obtain ⟨hh,hq,hw,hl,hn⟩ := pos hk hm.le hy
  have := hk 0
  have ha : 0 < a k m y := div_pos (mul_pos hm hy) hd
  have ha' : 0 < a k m u := div_pos (mul_pos hm hu) hd'
  have da : a k m y ≤ a k m u := by
    have h : den k m u ≤ den k m y := sub_le_sub_left (mul_le_mul_of_nonneg_left hle hq.le) _
    unfold a; gcongr
  have dw : W k m y ≤ W k m u := by unfold W; gcongr
  have dl : L k m y ≤ L k m u := by unfold L; gcongr
  have dn : N k m y ≤ N k m u := by unfold N; gcongr
  by_contra! hlt
  have df : free k m F u < free k m E y := by
    unfold free
    linarith [mul_le_mul dw da ha.le (hw.le.trans dw)]
  have neq : need k m E y < need k m F u := by
    unfold need
    apply add_lt_add_of_le_of_lt
    · exact add_le_add hle (mul_le_mul dl da ha.le (hl.le.trans dl))
    · exact (div_lt_div_of_pos_left (mul_pos hn ha) hf' df).trans_le
        (div_le_div_of_nonneg_right (mul_le_mul dn da ha.le (hn.le.trans dn)) hf'.le)
  exact neq.ne (h1.symm.trans h2)

theorem exists_output (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hi : 0 < I) :
    ∃ y, hit k m E I y := by
  obtain ⟨hh,hq,_,_,_⟩ := pos hk hm.le zero_lt_one
  have := hk 2
  let f := fun y => W k m y*m*y-E*den k m y
  have h0 : f 0 < 0 := by
    simp only [f,den,mul_zero,sub_zero,zero_sub]; exact neg_neg_of_pos (by positivity)
  have ht : 0 < f (k 2/q k m) := by
    simp only [f,den,mul_div_cancel₀ _ hq.ne',sub_self,mul_zero,sub_zero,W]
    positivity
  obtain ⟨z,⟨hl,hr⟩,eq⟩ := intermediate_value_Icc (div_pos (hk 2) hq).le
    (show ContinuousOn f _ by unfold f W den; fun_prop) ⟨h0.le,ht.le⟩
  have hz := hl.lt_of_ne (by rintro rfl; linarith)
  have hw := (pos hk hm.le hz).2.2.1
  have hd : 0 < den k m z := by
    unfold f at eq
    exact pos_of_mul_pos_right ((sub_eq_zero.mp eq) ▸ (show 0 < W k m z*m*z by positivity)) he.le
  have hden : ∀ y ∈ Set.Icc 0 z, 0 < den k m y := fun y h =>
    hd.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left h.2 hq.le) _)
  have hfree : free k m E z = 0 := by
    unfold f at eq
    unfold free a
    rw [sub_eq_zero,← mul_div_assoc,eq_div_iff hd.ne']
    linarith
  let G := fun y => (y+L k m y*a k m y-I)*free k m E y+N k m y*a k m y
  have ha : ContinuousOn (a k m) (Set.Icc 0 z) :=
    ContinuousOn.div (by fun_prop) (by unfold den; fun_prop) (fun y h => (hden y h).ne')
  have hG : ContinuousOn G (Set.Icc 0 z) := by unfold G L free W N; fun_prop
  have g0 : G 0 < 0 := by simpa [G,a,free] using mul_neg_of_neg_of_pos (neg_neg_of_pos hi) he
  have gz : 0 < G z := by
    simp only [G,hfree,mul_zero,zero_add]
    exact mul_pos (pos hk hm.le hz).2.2.2.2 (div_pos (mul_pos hm hz) hd)
  obtain ⟨y,⟨h1,h2⟩,h3⟩ := intermediate_value_Icc hz.le hG ⟨g0.le,gz.le⟩
  have hy := h1.lt_of_ne (by rintro rfl; linarith)
  have hlt := h2.lt_of_ne (by intro e; rw [e] at h3; linarith)
  have dy := hden y ⟨h1,h2⟩
  have hfy : 0 < free k m E y := by
    have hw' : W k m y < W k m z := by unfold W; gcongr
    have hdy : den k m z < den k m y := sub_lt_sub_left (mul_lt_mul_of_pos_left hlt hq) _
    have hwy := (pos hk hm.le hy).2.2.1
    rw [← hfree]
    unfold free a
    gcongr
  refine ⟨y,(reduce hk hm).mpr ⟨hy,dy,hfy,?_⟩⟩
  unfold G at h3
  unfold need
  rw [eq_comm,← eq_sub_iff_add_eq',div_eq_iff hfy.ne']
  linarith

theorem no_optimum (hk : ∀ i, 0 < k i) (hm : 0 < m) (hi : 0 < I)
    (hy : hit k m E I y) : ∃ F u, E < F ∧ y < u ∧ hit k m F I u := by
  let F := max E 0+1
  have hf : E < F := by unfold F; linarith [le_max_left E (0:ℝ)]
  obtain ⟨u,hu⟩ := exists_output hk hm
    (show 0 < F by unfold F; linarith [le_max_right E (0:ℝ)]) hi
  exact ⟨F,u,hf,lt_of_not_ge fun h => hf.not_ge (more_enzyme hk hm hu hy h),hu⟩


variable (k E)

def out (p : ℝ × ℝ) := idhACRValue k-p.1*p.2
def divisor (p : ℝ × ℝ) := q k (p.1^2)*p.2+
  p.1*h k (p.1^2)*idhACRValue k*(k 5/(k 4+k 5)-1)
def scaled (p : ℝ × ℝ) := out k p/divisor k p
def sensor (p : ℝ × ℝ) := E-W k (p.1^2) (out k p)*p.1*scaled k p
def profile (p : ℝ × ℝ) := p.2*(L k (p.1^2) (out k p)*scaled k p+
  N k (p.1^2) (out k p)*scaled k p/sensor k E p)
def K := idhACRValue k/q k 0*(L k 0 (idhACRValue k)+N k 0 (idhACRValue k)/E)

variable {k E}

theorem threshold_law (hk : ∀ i, 0 < k i) (he : 0 < E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∃ y, hit k m E (idhACRValue k) y ∧
      |y - (idhACRValue k - Real.sqrt m * Real.sqrt (K k E))| ≤ C * m := by
  have := hk 2; have := hk 3; have := hk 4; have := hk 5
  have hy : 0 < idhACRValue k := by unfold idhACRValue; positivity
  obtain ⟨_,hq,_,hl,hn⟩ := pos hk le_rfl hy
  have hK : 0 < K k E := by unfold K; positivity
  let r := Real.sqrt (K k E)
  have hr : 0 < r := Real.sqrt_pos.mpr hK
  have hd : 0 < divisor k (0,r) := by simpa [divisor] using mul_pos hq hr
  have hs : 0 < sensor k E (0,r) := by simpa [sensor] using he
  have ho : 0 < out k (0,r) := by simpa [out] using hy
  have hc : ContDiffAt ℝ 2 (out k) (0,r) := by unfold out; fun_prop
  have hdiv : ContDiffAt ℝ 2 (divisor k) (0,r) := by
    unfold divisor q h; fun_prop (disch := positivity)
  have ha : ContDiffAt ℝ 2 (scaled k) (0,r) := by
    unfold scaled; fun_prop (disch := exact hd.ne')
  have hp : ContDiffAt ℝ 2 (sensor k E) (0,r) := by
    unfold sensor W h; fun_prop (disch := positivity)
  refine square_law hK (P := profile k E) (hit := fun m => hit k m E (idhACRValue k)) ?_ ?_ ?_
  · unfold profile L N h
    fun_prop (disch := first | exact hs.ne' | positivity)
  · intro z hz
    simp only [profile,scaled,divisor,sensor,out,K,
      zero_pow (by norm_num : 2 ≠ 0),zero_mul,mul_zero,add_zero,sub_zero]
    field_simp
  · filter_upwards [hdiv.continuousAt.eventually (lt_mem_nhds hd),
      hc.continuousAt.eventually (lt_mem_nhds ho),hp.continuousAt.eventually (lt_mem_nhds hs),
      (continuousAt_snd (p := ((0:ℝ),r))).eventually (lt_mem_nhds hr)] with p h1 h2 h3 h4 ht h5
    have hsc : 0 < scaled k p := div_pos h2 h1
    have eq : den k (p.1^2) (out k p) = p.1*divisor k p := by
      unfold den out divisor q h idhACRValue
      field_simp
      ring
    change hit k (p.1^2) E _ (out k p)
    refine assemble hk (by positivity) h2 (mul_pos ht hsc) h3 ?_ ?_ ?_
    · have key : divisor k p*scaled k p = out k p := mul_div_cancel₀ _ (ne_of_gt h1)
      rw [eq]
      linear_combination p.1^2*key
    · unfold sensor; ring
    · rw [sq,profile] at h5
      have e := mul_left_cancel₀ (ne_of_gt h4) h5
      have e' : idhACRValue k-out k p = p.1*p.2 := by unfold out; ring
      simp only [div_eq_mul_inv] at e ⊢
      linear_combination e'+p.1*e

end LeanTheory.CRN.Design.Growth.IDH
