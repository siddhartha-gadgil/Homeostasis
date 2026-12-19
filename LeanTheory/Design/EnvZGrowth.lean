/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZOmpR
public import Mathlib.Analysis.Real.Sqrt

/-! # Balanced growth in the ADP-dependent EnvZ–OmpR model (N-009) -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Growth

def Steady (k : Fin 11 → ℝ) (m E I : ℝ) (x : Fin 8 → ℝ) : Prop :=
  ∀ i, envzNet.massActionField k x i +
    m * (![0,E,0,0,I,0,0,0] i - x i) = 0

variable {k : Fin 11 → ℝ} {m E I a z T p r c y h : ℝ}

theorem balances (hm : 0 < m) :
    Steady k m E I ![a,z,T,p,r,c,y,h] ↔
    (k 9 + k 10 + m)*h = k 8*a*y ∧
    k 1*z = (k 0+m)*a+m*h ∧
    (k 3+k 4+m)*T = k 2*z ∧
    k 7*c = (k 10+m)*h+m*y ∧
    k 5*p*r = (k 6+k 7+m)*c ∧
    k 4*T = (k 7+m)*c+m*p ∧
    E = a+z+T+p+c+h ∧ I = r+c+y+h := by
  unfold Steady
  rw [envz_field]
  constructor
  · intro H
    have e0 : -k 0*a+k 9*h+k 10*h+k 1*z-k 8*a*y+m*(0-a) = 0 := H 0
    have e1 : k 0*a-k 1*z-k 2*z+k 3*T+k 7*c+m*(E-z) = 0 := H 1
    have e2 : k 2*z-k 3*T-k 4*T+m*(0-T) = 0 := H 2
    have e3 : k 4*T-k 5*p*r+k 6*c+m*(0-p) = 0 := H 3
    have e4 : k 10*h-k 5*p*r+k 6*c+m*(I-r) = 0 := H 4
    have e5 : k 5*p*r-k 6*c-k 7*c+m*(0-c) = 0 := H 5
    have e6 : k 9*h+k 7*c-k 8*a*y+m*(0-y) = 0 := H 6
    have e7 : -k 9*h-k 10*h+k 8*a*y+m*(0-h) = 0 := H 7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [e7]
    · linarith only [e0,e7]
    · linarith only [e2]
    · linarith only [e6,e7]
    · linarith only [e5]
    · linarith only [e3,e5]
    · apply mul_left_cancel₀ hm.ne'
      linarith only [e0,e1,e2,e3,e5,e7]
    · apply mul_left_cancel₀ hm.ne'
      linarith only [e4,e5,e6,e7]
  · rintro ⟨hh,hz,ht,hc,hr,hp,rfl,rfl⟩ i
    fin_cases i <;> simp <;> linarith

def H (k : Fin 11 → ℝ) (m : ℝ) := k 8 / (k 9+k 10+m)
def J (k : Fin 11 → ℝ) (m : ℝ) := k 2*k 4 / ((k 3+k 4+m)*k 1)
def g (k : Fin 11 → ℝ) (m : ℝ) := 1+m/k 7
def b (k : Fin 11 → ℝ) (m : ℝ) := (k 10+m)*H k m/k 7
def n (k : Fin 11 → ℝ) (m : ℝ) := (k 6+k 7+m)/k 5
def D (k : Fin 11 → ℝ) (m y : ℝ) :=
  J k m*(k 0+m) + H k m*(m*J k m-g k m*(k 10+m))*y
def f (k : Fin 11 → ℝ) (m y : ℝ) := m*y/D k m y

/-- Eliminate five linear balances before dividing by the remaining coefficient. -/
theorem reduced (hk : ∀ i, 0 < k i) (hm : 0 < m) (hp : 0 < p) :
    Steady k m E I ![a,z,T,p,r,c,y,h] ↔
    h = H k m*a*y ∧
    z = ((k 0+m)*a+m*h)/k 1 ∧
    T = k 2*z/(k 3+k 4+m) ∧
    c = b k m*a*y + m*y/k 7 ∧
    r = n k m*c/p ∧
    a*D k m y = m*(p+g k m*y) ∧
    E = a+z+T+p+c+h ∧ I = r+c+y+h := by
  have h1 := hk 1
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h7 := hk 7
  have h9 := hk 9
  have h10 := hk 10
  rw [balances hm]
  have eh : (k 9+k 10+m)*h = k 8*a*y ↔ h = H k m*a*y := by
    unfold H
    field_simp
  rw [eh, and_congr_right_iff]
  intro hh
  have ez : k 1*z = (k 0+m)*a+m*h ↔ z = ((k 0+m)*a+m*h)/k 1 := by
    rw [eq_div_iff h1.ne', mul_comm z]
  have et : (k 3+k 4+m)*T = k 2*z ↔ T = k 2*z/(k 3+k 4+m) := by
    rw [eq_div_iff (by positivity), mul_comm T]
  have ec : k 7*c = (k 10+m)*h+m*y ↔ c = b k m*a*y + m*y/k 7 := by
    rw [hh]
    unfold b
    field_simp
  have er : k 5*p*r = (k 6+k 7+m)*c ↔ r = n k m*c/p := by
    unfold n
    field_simp
  rw [ez, et, ec, er]
  refine and_congr_right fun hz => and_congr_right fun ht =>
    and_congr_right fun hc => and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [ht,hz,hc,hh]
  have key : k 4*(k 2*(((k 0+m)*a+m*(H k m*a*y))/k 1)/(k 3+k 4+m)) -
      ((k 7+m)*(b k m*a*y+m*y/k 7)+m*p) = a*D k m y-m*(p+g k m*y) := by
    unfold D b J g
    field_simp
    ring
  exact sub_eq_zero.symm.trans ((congrArg (· = 0) key).to_iff.trans sub_eq_zero)


/-- Total regulator needed for a target as a function of the ratio y/p. -/
def cost (A B C s : ℝ) := C + A/s + B*s

variable {A B C s : ℝ}

theorem cost_gap (ha : 0 < A) (hb : 0 < B) (hs : 0 < s) (C : ℝ) :
    cost A B C s - (C + 2*Real.sqrt (A*B)) =
      (Real.sqrt A - Real.sqrt B*s)^2/s := by
  unfold cost
  rw [Real.sqrt_mul ha.le]
  field_simp
  linear_combination -(Real.sq_sqrt ha.le) - s^2*(Real.sq_sqrt hb.le)

theorem cost_min (ha : 0 < A) (hb : 0 < B) (hs : 0 < s) (C : ℝ) :
    C + 2*Real.sqrt (A*B) ≤ cost A B C s ∧
    (cost A B C s = C + 2*Real.sqrt (A*B) ↔ s = Real.sqrt (A/B)) := by
  constructor
  · rw [← sub_nonneg, cost_gap ha hb hs]
    positivity
  · rw [← sub_eq_zero, cost_gap ha hb hs, div_eq_zero_iff, or_iff_left hs.ne',
        sq_eq_zero_iff, sub_eq_zero, Real.sqrt_div ha.le, eq_div_iff (by positivity),
        mul_comm s, eq_comm]

/-- The two ratios attaining any strictly supercritical total, with no other roots. -/
theorem cost_two (ha : 0 < A) (hb : 0 < B) (hi : C + 2 * Real.sqrt (A * B) < I) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ ∀ s : ℝ, 0 < s →
      (cost A B C s = I ↔ s = l ∨ s = u) := by
  let d := I-C
  have hd : 2*Real.sqrt (A*B) < d := by unfold d; linarith
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have hq : 0 < d^2-4*A*B := by
    nlinarith [Real.sq_sqrt (show 0 ≤ A*B by positivity),
      pow_lt_pow_left₀ hd (by positivity) (show (2:ℕ) ≠ 0 by norm_num)]
  let q := Real.sqrt (d^2-4*A*B)
  have hq0 : 0 < q := Real.sqrt_pos.2 hq
  have hsq : q^2 = d^2-4*A*B := Real.sq_sqrt hq.le
  have hlt : q < d := by nlinarith [mul_pos ha hb]
  refine ⟨(d-q)/(2*B), (d+q)/(2*B), div_pos (sub_pos.mpr hlt) (by positivity),
    (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith), ?_⟩
  intro s hs
  have key : (2*B*s-(d-q))*(2*B*s-(d+q)) = 4*B*s*(cost A B C s-I) := by
    unfold cost
    field_simp
    unfold d at *
    linear_combination -hsq
  rw [eq_div_iff (by positivity), eq_div_iff (by positivity), mul_comm s,
      ← sub_eq_zero (a := 2*B*s) (b := d-q), ← sub_eq_zero (a := 2*B*s) (b := d+q),
      ← mul_eq_zero, key, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]


def adp (k : Fin 11 → ℝ) (m y s : ℝ) := f k m y*(1/s+g k m)
def U (k : Fin 11 → ℝ) (m : ℝ) :=
  1 + (1+k 2/(k 3+k 4+m))*((k 0+m)/k 1)
def V (k : Fin 11 → ℝ) (m : ℝ) :=
  (1+k 2/(k 3+k 4+m))*(m*H k m/k 1)+b k m+H k m
def enzyme (k : Fin 11 → ℝ) (m y s : ℝ) :=
  y/s+(U k m+V k m*y)*adp k m y s+m*y/k 7
def ca (k : Fin 11 → ℝ) (m y : ℝ) := (H k m+b k m)*y*f k m y
def cb (k : Fin 11 → ℝ) (m y : ℝ) := n k m*(b k m*g k m*f k m y+m/k 7)
def cc (k : Fin 11 → ℝ) (m y : ℝ) :=
  y+m*y/k 7+g k m*ca k m y+n k m*b k m*f k m y
def regulator (k : Fin 11 → ℝ) (m y s : ℝ) :=
  cost (ca k m y) (cb k m y) (cc k m y) s

def state (k : Fin 11 → ℝ) (m y s : ℝ) : Fin 8 → ℝ :=
  let a := adp k m y s
  let h := H k m*a*y
  let z := ((k 0+m)*a+m*h)/k 1
  let c := b k m*a*y+m*y/k 7
  ![a,z,k 2*z/(k 3+k 4+m),y/s,n k m*c/(y/s),c,y,h]

def PositiveSteady (k : Fin 11 → ℝ) (m E I : ℝ) (x : Fin 8 → ℝ) :=
  (∀ i, 0 < x i) ∧ Steady k m E I x

theorem coefficients (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    0 < H k m ∧ 0 < J k m ∧ 0 < g k m ∧ 0 < b k m ∧ 0 < n k m ∧
    0 < U k m ∧ 0 < V k m := by
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4
  have := hk 5; have := hk 6; have := hk 7; have := hk 8; have := hk 9; have := hk 10
  unfold U V b H J g n
  repeat' constructor
  all_goals positivity

theorem totals (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y) (hs : 0 < s)
    (hd : 0 < D k m y) :
    PositiveSteady k m E I (state k m y s) ↔
      E = enzyme k m y s ∧ I = regulator k m y s := by
  obtain ⟨hh,_,hg,hb,hn,_,_⟩ := coefficients hk hm
  have := hk 0; have := hk 1; have := hk 2; have := hk 3; have := hk 4; have := hk 7
  have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
  have ha : 0 < adp k m y s := by unfold adp; positivity
  have pos : ∀ i, 0 < state k m y s i := by
    intro i
    fin_cases i <;> dsimp [state] <;> positivity
  have key : adp k m y s*D k m y = m*(y/s+g k m*y) := by
    unfold adp f
    field_simp
  unfold PositiveSteady
  rw [and_iff_right pos]
  unfold state
  dsimp only
  rw [reduced hk hm (by positivity)]
  simp only [key, true_and]
  unfold enzyme U V regulator cost cc ca cb adp
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · simp only [div_eq_mul_inv]; ring
    · field_simp; ring
  · rintro ⟨rfl,rfl⟩
    constructor
    · simp only [div_eq_mul_inv]; ring
    · field_simp; ring

theorem covers (hk : ∀ i, 0 < k i) (hm : 0 < m) {x : Fin 8 → ℝ}
    (hx : PositiveSteady k m E I x) :
    0 < D k m (x 6) ∧ x = state k m (x 6) (x 6/x 3) := by
  have hp := hx.1 3
  have hy := hx.1 6
  have ha := hx.1 0
  have hg := (coefficients hk hm).2.2.1
  have he : x = ![x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7] := by funext i; fin_cases i <;> rfl
  have hs := hx.2
  rw [he, reduced hk hm hp] at hs
  obtain ⟨hh,hz,ht,hc,hr,key,_⟩ := hs
  have hd : 0 < D k m (x 6) := pos_of_mul_pos_right (key.symm ▸
    (show 0 < m*(x 3+g k m*x 6) by positivity)) ha.le
  have eq : adp k m (x 6) (x 6/x 3) = x 0 := by
    unfold adp f
    apply mul_right_cancel₀ hd.ne'
    rw [key]
    field_simp
  refine ⟨hd, he.trans ?_⟩
  have ep : x 6/(x 6/x 3) = x 3 := by field_simp
  simp only [state, eq, ep, hr, hc, ht, hz, hh]


def Achieves (k : Fin 11 → ℝ) (m E I y : ℝ) :=
  ∃ x, PositiveSteady k m E I x ∧ x 6 = y

theorem achieves_iff (hk : ∀ i, 0 < k i) (hm : 0 < m) :
    Achieves k m E I y ↔ 0 < y ∧ 0 < D k m y ∧
      ∃ s, 0 < s ∧ E = enzyme k m y s ∧ I = regulator k m y s := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hd,he⟩ := covers hk hm hx
    have hs := div_pos (hx.1 6) (hx.1 3)
    exact ⟨hx.1 6,hd,_,hs,(totals hk hm (hx.1 6) hs hd).mp
      (show PositiveSteady k m E I (state k m (x 6) (x 6/x 3)) from
        (congrArg (PositiveSteady k m E I) he).mp hx)⟩
  · rintro ⟨hy,hd,s,hs,he,hi⟩
    exact ⟨_,(totals hk hm hy hs hd).mpr ⟨he,hi⟩,rfl⟩

def minimum (k : Fin 11 → ℝ) (m y : ℝ) :=
  cc k m y + 2*Real.sqrt (ca k m y*cb k m y)
def best (k : Fin 11 → ℝ) (m y : ℝ) :=
  Real.sqrt (ca k m y/cb k m y)

theorem pos_coeff (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y)
    (hd : 0 < D k m y) :
    0 < ca k m y ∧ 0 < cb k m y ∧ 0 < best k m y := by
  obtain ⟨hh,_,hg,hb,hn,_,_⟩ := coefficients hk hm
  have := hk 7
  have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
  unfold best ca cb
  exact ⟨by positivity,by positivity,by positivity⟩

theorem enzyme_anti (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y)
    (hd : 0 < D k m y) {t : ℝ} (hs : 0 < s) (hst : s < t) :
    enzyme k m y t < enzyme k m y s := by
  obtain ⟨_,_,hg,_,_,hu,hv⟩ := coefficients hk hm
  have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
  unfold enzyme adp
  gcongr

theorem threshold (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y)
    (hd : 0 < D k m y) :
    (∀ E I, Achieves k m E I y → minimum k m y ≤ I) ∧
    (∀ E, Achieves k m E (minimum k m y) y ↔ E = enzyme k m y (best k m y)) := by
  obtain ⟨ha,hb,hs⟩ := pos_coeff hk hm hy hd
  constructor
  · intro E I h
    obtain ⟨_,_,s,hp,_,rfl⟩ := (achieves_iff hk hm).mp h
    exact (cost_min ha hb hp _).1
  · intro E
    rw [achieves_iff hk hm]
    constructor
    · rintro ⟨_,_,s,hp,he,hi⟩
      exact he.trans (congrArg (enzyme k m y) ((cost_min ha hb hp _).2.mp hi.symm))
    · intro he
      exact ⟨hy,hd,_,hs,he,((cost_min ha hb hs _).2.mpr rfl).symm⟩

theorem two_abundances (hk : ∀ i, 0 < k i) (hm : 0 < m) (hy : 0 < y)
    (hd : 0 < D k m y) (hi : minimum k m y < I) :
    ∃ L R : ℝ, 0 < L ∧ L < R ∧ ∀ E, Achieves k m E I y ↔ E = L ∨ E = R := by
  obtain ⟨ha,hb,_⟩ := pos_coeff hk hm hy hd
  obtain ⟨l,u,hl,hlu,roots⟩ := cost_two ha hb (C := cc k m y) hi
  have hu := hl.trans hlu
  refine ⟨enzyme k m y u,enzyme k m y l,?_,enzyme_anti hk hm hy hd hl hlu,?_⟩
  · obtain ⟨_,_,hg,_,_,hU,hV⟩ := coefficients hk hm
    have := hk 7
    have hf : 0 < f k m y := div_pos (mul_pos hm hy) hd
    unfold enzyme adp
    positivity
  · intro E
    rw [achieves_iff hk hm]
    constructor
    · rintro ⟨_,_,t,ht,rfl,hi'⟩
      rcases (roots t ht).mp hi'.symm with rfl|rfl
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rintro (rfl|rfl)
      · exact ⟨hy,hd,u,hu,rfl,((roots u hu).mpr (.inr rfl)).symm⟩
      · exact ⟨hy,hd,l,hl,rfl,((roots l hl).mpr (.inl rfl)).symm⟩

end LeanTheory.CRN.Design.Growth
