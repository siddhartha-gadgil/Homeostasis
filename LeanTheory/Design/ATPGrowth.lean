/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.Abundance
public import LeanTheory.Design.EnvZOmpRATP

/-! # Balanced growth with the ATP-dependent sensor (Fig. 2B) -/

@[expose] public section
noncomputable section
open Filter Topology
namespace LeanTheory.CRN.Design.Growth.ATP

variable (k : Fin 9 → ℝ) (m : ℝ)

def hit (E I y : ℝ) :=
  ∃ x : Fin 7 → ℝ, (∀ i, 0 < x i) ∧ x 5 = y ∧
    ∀ i, atpNet.massActionField k x i + m*(![E,0,0,I,0,0,0] i-x i) = 0

def h := k 6/(k 7+k 8+m)
def b := (k 8+m)*h k m/k 5
def n := (k 4+k 5+m)/k 3
def g := 1+m/k 5
def q := g k m*(k 8+m)*h k m
def den (y : ℝ) := k 2-q k m*y
def W (y : ℝ) := 1+(k 1+k 2+m+m*h k m*y)/k 0+(b k m+h k m)*y
def total (y a p : ℝ) :=
  y+(b k m+h k m)*a*y+m*y/k 5+n k m*(b k m*a*y+m*y/k 5)/p

variable {k m} {E I y a p r c z w : ℝ}

theorem pos (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) :
    0 < h k m ∧ 0 < b k m ∧ 0 < n k m ∧ 0 < g k m ∧ 0 < q k m := by
  have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7; have := hk 8
  unfold q b h n g
  exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩

theorem balances (hm : 0 < m) :
    (∀ i, atpNet.massActionField k ![z,a,p,r,c,y,w] i +
      m*(![E,0,0,I,0,0,0] i-(![z,a,p,r,c,y,w] i)) = 0) ↔
    (k 7+k 8+m)*w = k 6*a*y ∧ k 0*z = (k 1+k 2+m)*a+m*w ∧
    k 5*c = (k 8+m)*w+m*y ∧ k 3*p*r = (k 4+k 5+m)*c ∧
    k 2*a = (k 5+m)*c+m*p ∧ E = z+a+p+c+w ∧ I = r+c+y+w := by
  rw [atp_field]
  constructor
  · intro H
    have e0 : -k 0*z+k 1*a+k 5*c + m*(E-z) = 0 := H 0
    have e1 : k 0*z-k 1*a-k 2*a-k 6*a*y+k 7*w+k 8*w + m*(0-a) = 0 := H 1
    have e2 : k 2*a-k 3*p*r+k 4*c + m*(0-p) = 0 := H 2
    have e3 : -k 3*p*r+k 4*c+k 8*w + m*(I-r) = 0 := H 3
    have e4 : k 3*p*r-k 4*c-k 5*c + m*(0-c) = 0 := H 4
    have e5 : k 5*c-k 6*a*y+k 7*w + m*(0-y) = 0 := H 5
    have e6 : k 6*a*y-k 7*w-k 8*w + m*(0-w) = 0 := H 6
    refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
    · apply mul_left_cancel₀ hm.ne'; linarith
    · apply mul_left_cancel₀ hm.ne'; linarith
  · rintro ⟨hw,hz,hc,hr,ha,rfl,rfl⟩ i
    fin_cases i <;> simp <;> linarith

theorem reduce (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    hit k m E I y ↔ 0 < y ∧ ∃ a p, 0 < a ∧ 0 < p ∧
      den k m y * a = m * (p + g k m * y) ∧
      E = p + W k m y * a + m * y / k 5 ∧ I = total k m y a p := by
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 5
  have := hk 7; have := hk 8
  have aux (z a p r c w : ℝ) (hp : 0 < p) :
      (∀ i, atpNet.massActionField k ![z,a,p,r,c,y,w] i +
        m*(![E,0,0,I,0,0,0] i-(![z,a,p,r,c,y,w] i)) = 0) ↔
      w = h k m*a*y ∧ z = ((k 1+k 2+m)*a+m*w)/k 0 ∧
      c = b k m*a*y+m*y/k 5 ∧ r = n k m*c/p ∧
      den k m y*a = m*(p+g k m*y) ∧ E = p+W k m y*a+m*y/k 5 ∧ I = total k m y a p := by
    rw [balances hm]
    have hw : (k 7+k 8+m)*w = k 6*a*y ↔ w = h k m*a*y := by unfold h; field_simp
    have hz : k 0*z = (k 1+k 2+m)*a+m*w ↔ z = ((k 1+k 2+m)*a+m*w)/k 0 := by field_simp
    have hr : k 3*p*r = (k 4+k 5+m)*c ↔ r = n k m*c/p := by unfold n; field_simp
    rw [hw,hz,hr]
    refine and_congr_right fun hw' => and_congr_right fun hz' => ?_
    have hc : k 5*c = (k 8+m)*w+m*y ↔ c = b k m*a*y+m*y/k 5 := by
      rw [hw']; unfold b; field_simp
    rw [hc]
    refine and_congr_right fun hc' => and_congr_right fun hr' => ?_
    rw [hr',hc',hz',hw']
    have eq : k 2*a-((k 5+m)*(b k m*a*y+m*y/k 5)+m*p) =
        den k m y*a-m*(p+g k m*y) := by unfold den q b g; field_simp; ring
    refine and_congr (sub_eq_zero.symm.trans ((congrArg (· = 0) eq).to_iff.trans sub_eq_zero))
      (and_congr ?_ ?_)
    · unfold W; ring_nf
    · unfold total; ring_nf
  constructor
  · rintro ⟨x,hx,rfl,hs⟩
    have heq : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6] := by funext i; fin_cases i <;> rfl
    rw [heq] at hs
    exact ⟨hx 5,x 1,x 2,hx 1,hx 2,((aux _ _ _ _ _ _ (hx 2)).mp hs).2.2.2.2⟩
  · rintro ⟨hy,a,p,ha,hp,hden,hE,hI⟩
    obtain ⟨hh,hb,hn,_,_⟩ := pos hk hm.le
    let w := h k m*a*y
    let c := b k m*a*y+m*y/k 5
    have hw : 0 < w := by unfold w; positivity
    have hc : 0 < c := by unfold c; positivity
    refine ⟨![((k 1+k 2+m)*a+m*w)/k 0,a,p,n k m*c/p,c,y,w],?_,rfl,
      (aux _ _ _ _ _ _ hp).mpr ⟨rfl,rfl,rfl,rfl,hden,hE,hI⟩⟩
    intro i; fin_cases i <;> dsimp <;> positivity


variable (k m y)

def f := m/den k m y
def A := n k m*(b k m*f k m y*g k m*y*y+m*y/k 5)
def B := (h k m+b k m)*y*f k m y
def C := y+m*y/k 5+B k m y*g k m*y+n k m*b k m*f k m y*y
def burden := C k m y+2*Real.sqrt (A k m y*B k m y)
def load (s : ℝ) := 1/s+W k m y*(f k m y*(1/s+g k m*y))+m*y/k 5
def valid := 0 < y ∧ 0 < den k m y

variable {k m y}

theorem params (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : valid k m y) :
    0 < f k m y ∧ 0 < W k m y ∧ 0 < A k m y ∧ 0 < B k m y := by
  have := hk 0; have := hk 1; have := hk 2; have := hk 5
  obtain ⟨hh,hb,hn,hg,_⟩ := pos hk hm.le
  obtain ⟨hy,hd⟩ := hy
  have hf : 0 < f k m y := div_pos hm hd
  unfold W A B
  exact ⟨hf,by positivity,by positivity,by positivity⟩

theorem hit_valid (hk : ∀ i, 0 < k i) (hm : 0 < m) (hx : hit k m E I y) :
    valid k m y := by
  obtain ⟨hy,a,p,ha,hp,h,_⟩ := (reduce hk hm).mp hx
  have := (pos hk hm.le).2.2.2.1
  exact ⟨hy,pos_of_mul_pos_left (show 0 < den k m y*a by rw [h]; positivity) ha.le⟩

def chart (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : valid k m y) :
    Chart (fun E I => hit k m E I y) where
  A := B k m y
  B := A k m y
  C := C k m y
  enzyme := load k m y
  ha := (params hk hm hy).2.2.2
  hb := (params hk hm hy).2.2.1
  pos := by
    intro s hs
    obtain ⟨hf,hw,_⟩ := params hk hm hy
    have := hk 5; have := hy.1; have := (pos hk hm.le).2.2.2.1
    unfold load; positivity
  anti := by
    intro s t hs hst
    obtain ⟨hf,hw,_⟩ := params hk hm hy
    unfold load
    gcongr
  iff_hit := by
    intro E I
    have hd := hy.2
    have hg := (pos hk hm.le).2.2.2.1
    have hh := hy.1
    have hf := (params hk hm hy).1
    have aux (s : ℝ) (hs : 0 < s) :
        total k m y (f k m y*(1/s+g k m*y)) (1/s) =
        cost (B k m y) (A k m y) (C k m y) s := by
      unfold total cost C A B
      field_simp
      ring
    rw [reduce hk hm]
    constructor
    · rintro ⟨_,a,p,ha,hp,he,hE,hI⟩
      have s := one_div_pos.mpr hp
      have eq : a = f k m y*(p+g k m*y) := by unfold f; field_simp; linarith
      subst a
      refine ⟨_,s,?_,?_⟩
      · simpa only [load,one_div_one_div] using hE
      · rw [← aux _ s,one_div_one_div]
        exact hI
    · rintro ⟨s,hs,rfl,hi⟩
      refine ⟨hh,_,_,?_,one_div_pos.mpr hs,?_,rfl,hi.trans (aux _ hs).symm⟩
      · positivity
      · unfold f; field_simp

theorem burden_eq (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : valid k m y) :
    (chart hk hm hy).floor = burden k m y := by
  simp only [Chart.floor,chart,burden,mul_comm (B k m y)]

theorem inc (hk : ∀ i, 0 < k i) (hm : 0 < m) {z : ℝ}
    (hy : valid k m y) (hz : valid k m z) (hlt : y < z) :
    burden k m y < burden k m z := by
  obtain ⟨hh,hb,hn,hg,hq⟩ := pos hk hm.le
  obtain ⟨hf,_,ha,hB⟩ := params hk hm hy
  obtain ⟨hf',_,ha',hB'⟩ := params hk hm hz
  have := hk 5
  have := hy.1; have := hz.1
  have hff : f k m y < f k m z := div_lt_div_of_pos_left hm hz.2
    (sub_lt_sub_left (mul_lt_mul_of_pos_left hlt hq) _)
  have h1 : A k m y < A k m z := by unfold A; gcongr
  have h2 : B k m y < B k m z := by unfold B; gcongr
  unfold burden C
  gcongr


theorem optimum (hk : ∀ i, 0 < k i) (hm : 0 < m) (hi : 0 < I) :
    Peak (hit k m) I := by
  obtain ⟨hh,hb,hn,hg,hq⟩ := pos hk hm.le
  have := hk 5
  have := hk 2
  have down (x z : ℝ) (hx : valid k m x) (hz : 0 < z) (hlt : z < x) :
      valid k m z := ⟨hz,hx.2.trans (sub_lt_sub_left (mul_lt_mul_of_pos_left hlt hq) _)⟩
  refine peak_of_charts (ok := valid k m) (fun _ hy => chart hk hm hy) (fun _ h => h.1)
    (fun _ _ _ => hit_valid hk hm) down ?_ ?_
  · intro y z hy hz h
    rw [burden_eq,burden_eq]
    exact inc hk hm hy hz h
  let z := k 2*I/(q k m*I+n k m*b k m*m)
  have hz : 0 < z := by unfold z; positivity
  have key : I*den k m z = n k m*b k m*m*z := by
    unfold den z
    field_simp
    ring
  have hd : 0 < den k m z := pos_of_mul_pos_right
    (show 0 < I*den k m z by rw [key]; positivity) hi.le
  obtain ⟨hf,_,ha,hB⟩ := params hk hm ⟨hz,hd⟩
  have htop : I ≤ burden k m z := by
    have h1 : n k m*b k m*f k m z*z = I := by
      unfold f
      field_simp
      linarith
    unfold burden C
    rw [h1]
    linarith [Real.sqrt_nonneg (A k m z*B k m z),
      show 0 < B k m z*g k m*z by positivity,show 0 < m*z/k 5 by positivity]
  have hcont : ContinuousOn (burden k m) (Set.Icc 0 z) := by
    have hf' : ContinuousOn (f k m) (Set.Icc 0 z) := by
      apply ContinuousOn.div (by fun_prop) (by unfold den; fun_prop)
      exact fun y h => (hd.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left h.2 hq.le) _)).ne'
    unfold burden C A B
    fun_prop
  have hzero : burden k m 0 = 0 := by simp [burden,C,A,B]
  obtain ⟨y,⟨hl,hr⟩,he⟩ := intermediate_value_Icc hz.le hcont ⟨hzero.trans_le hi.le,htop⟩
  have hp := hl.lt_of_ne (by rintro rfl; linarith)
  have hv : valid k m y := ⟨hp,hd.trans_le
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hr hq.le) _)⟩
  exact ⟨y,hv,(burden_eq hk hm hv).trans he⟩


variable (k E)

def R (m : ℝ) := h k m*atpACRValue k*(k 8/(k 7+k 8)-1-(k 8+m)/k 5)
def out (p : ℝ × ℝ) := atpACRValue k-p.1*p.2
def divisor (p : ℝ × ℝ) :=
  q k (p.1^2)*p.2+p.1*(R k (p.1^2)+W k (p.1^2) (out k p))
def xt (p : ℝ × ℝ) := (E+out k p)/divisor k p
def xp (p : ℝ × ℝ) :=
  E-p.1*W k (p.1^2) (out k p)*xt k E p-p.1^2*out k p/k 5
def profile (p : ℝ × ℝ) :=
  p.2*((b k (p.1^2)+h k (p.1^2))*xt k E p*out k p+p.1*out k p/k 5+
    n k (p.1^2)*(b k (p.1^2)*xt k E p*out k p+p.1*out k p/k 5)/xp k E p)
def K := atpACRValue k*(E+atpACRValue k)*(1/k 5+1/k 8+(k 4+k 5)/(k 3*k 5*E))

variable {k E}

theorem ATP_pos (hk : ∀ i, 0 < k i) : 0 < atpACRValue k := by
  have := hk 2; have := hk 6; have := hk 7; have := hk 8
  unfold atpACRValue; positivity

theorem den_scale (hk : ∀ i, 0 < k i) (p : ℝ × ℝ) :
    den k (p.1^2) (out k p)+p.1^2*W k (p.1^2) (out k p) = p.1*divisor k p := by
  have := hk 5; have := hk 6; have := hk 7; have := hk 8
  have eq : k 2 = q k (p.1^2)*atpACRValue k+p.1^2*R k (p.1^2) := by
    unfold q R h g atpACRValue
    field_simp
    ring
  unfold den divisor
  unfold out
  linear_combination eq

theorem reconstruct (hk : ∀ i, 0 < k i) (he : 0 < E) (p : ℝ × ℝ)
    (hd : 0 < divisor k p) (hy : 0 < out k p) (hp : 0 < xp k E p)
    (hr : 0 < p.2) (ht : 0 < p.1) (heq : p.2 ^ 2 = profile k E p) :
    hit k (p.1^2) E (atpACRValue k) (out k p) := by
  have ha : 0 < xt k E p := div_pos (add_pos he hy) hd
  rw [reduce hk (by positivity)]
  refine ⟨hy,p.1*xt k E p,_,mul_pos ht ha,hp,?_,?_,?_⟩
  · have eq : divisor k p*xt k E p = E+out k p := mul_div_cancel₀ _ hd.ne'
    unfold xp g
    simp only [div_eq_mul_inv]
    linear_combination p.1*xt k E p*(den_scale hk p)+p.1^2*eq
  · unfold xp; ring
  · rw [sq,profile] at heq
    have e := mul_left_cancel₀ hr.ne' heq
    have e' : atpACRValue k-out k p = p.1*p.2 := by unfold out; ring
    unfold total
    simp only [div_eq_mul_inv] at e ⊢
    linear_combination e'+p.1*e

theorem threshold_law (hk : ∀ i, 0 < k i) (he : 0 < E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in 𝓝 (0:ℝ), 0 < m → ∃ y, hit k m E (atpACRValue k) y ∧
      |y - (atpACRValue k - Real.sqrt m * Real.sqrt (K k E))| ≤ C * m := by
  have := hk 3; have := hk 4; have := hk 5; have := hk 6; have := hk 7; have := hk 8
  have hy := ATP_pos hk
  have hK : 0 < K k E := by unfold K; positivity
  let a := Real.sqrt (K k E)
  have ha : 0 < a := Real.sqrt_pos.mpr hK
  have hd : 0 < divisor k (0,a) := by
    simpa [divisor] using mul_pos (pos hk le_rfl).2.2.2.2 ha
  have hp : 0 < xp k E (0,a) := by simpa [xp] using he
  have h0 : 0 < out k (0,a) := by simpa [out] using hy
  have ho : ContDiffAt ℝ 2 (out k) (0,a) := by unfold out; fun_prop
  have hw : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => W k (p.1^2) (out k p)) (0,a) := by
    unfold W b h; fun_prop (disch := positivity)
  have hdiv : ContDiffAt ℝ 2 (divisor k) (0,a) := by
    unfold divisor R q g h; fun_prop (disch := positivity)
  have hx : ContDiffAt ℝ 2 (xt k E) (0,a) := by unfold xt; fun_prop (disch := exact hd.ne')
  have hp' : ContDiffAt ℝ 2 (xp k E) (0,a) := by unfold xp; fun_prop
  refine square_law hK (P := profile k E) (hit := fun m => hit k m E (atpACRValue k)) ?_ ?_ ?_
  · unfold profile b n h
    fun_prop (disch := first | exact hp.ne' | positivity)
  · intro r hr
    have hh := (pos hk le_rfl).1
    simp only [profile,xt,xp,divisor,out,K,b,n,q,g,zero_pow (by norm_num : 2 ≠ 0),
      zero_mul,add_zero,sub_zero,zero_div,one_mul]
    field_simp
  · filter_upwards [hdiv.continuousAt.eventually (lt_mem_nhds hd),
      ho.continuousAt.eventually (lt_mem_nhds h0),hp'.continuousAt.eventually (lt_mem_nhds hp),
      (continuousAt_snd (p := ((0:ℝ),a))).eventually (lt_mem_nhds ha)] with p h1 h2 h3 h4
    exact reconstruct hk he p h1 h2 h3 h4

end LeanTheory.CRN.Design.Growth.ATP
