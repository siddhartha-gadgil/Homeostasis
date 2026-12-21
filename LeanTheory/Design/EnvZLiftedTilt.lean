/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedTransit

/-! # Exponential weighting by the phosphate balance -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Set Real

variable {k : Fin 11 → ℝ} {m E R : ℝ} {θ t : ℝ} {y : State}

theorem potential_drift (hk : ∀ i, 0 < k i) (m E R : ℝ) (x : State) :
    D k (velocity k m E R x) =
      k 0 * ratio k * x 0 - k 8 * β k * x 0 * x 6 - m * D k x := by
  obtain ⟨ha,hf,_⟩ := identities hk
  have h₇ : (k 9 + k 10) * β k = k 10 :=
    mul_div_cancel₀ _ (add_pos (hk 9) (hk 10)).ne'
  norm_num [D,Cut.total,H,A,Z,T,velocity,envz_field]
  linear_combination -x 1 * ha - x 2 * hf + x 7 * h₇

theorem potential_upper (hk : ∀ i, 0 < k i) {S : Set State}
    (hS : Core k m E R S) {x : State} (hx : x ∈ S) :
    D k x ≤ R + E := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  have hn := hS.nonneg x hx
  unfold D Cut.total H A Z T
  linarith only [he,hr,hn 0,hn 1,hn 4,hn 5,hn 7,mul_nonneg ht.le (hn 2),
    mul_nonneg ha.le (add_nonneg (hn 0) (hn 7)),mul_nonneg hb.le (hn 7)]

def multiplier (k : Fin 11 → ℝ) (m : ℝ) := 16 * k 8 / m

def loss (k : Fin 11 → ℝ) (m E R : ℝ) (x : State) :=
  m + multiplier k m * D k (velocity k m E R x)

theorem loss_lower (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hs : 32 * k 8 * (R + E) ≤ m) (hr : 64 * k 8 * R ≤ m)
    (ha : m ≤ 2 * k 0 * ratio k) {S : Set State}
    (hS : Core k m E R S) {x : State} (hx : x ∈ S) :
    m ^ 2 / 2 + 12 * k 8 * x 0 * (k 0 * ratio k) ≤ m * loss k m E R x := by
  have hn := hS.nonneg x hx
  have hR : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hy : x 6 ≤ R := by linarith only [hR,hn 4,hn 5,hn 7]
  have hb : β k ≤ 1 := by
    unfold β
    rw [div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith only [hk 9]
  have hv : 4 * k 8 * β k * x 6 ≤ k 0 * ratio k := by
    linarith only [hr,ha,hm,mul_le_mul_of_nonneg_left hy (hk 8).le,
      mul_le_mul_of_nonneg_left hb (mul_nonneg (hk 8).le (hn 6))]
  unfold loss multiplier
  rw [potential_drift hk,mul_add,← mul_assoc m, mul_div_cancel₀ _ hm.ne']
  linarith only [mul_le_mul_of_nonneg_left hs hm.le,
    mul_le_mul_of_nonneg_left (potential_upper hk hS hx) (mul_pos hm (hk 8)).le,
    mul_le_mul_of_nonneg_left hv (mul_nonneg (hk 8).le (hn 0))]


theorem local_test (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hθ : 0 ≤ θ) (hu : 16 * θ ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) (he : θ ≤ t)
    (hd : 4 * k 8 * Growth.Y k * t = m)
    {a l : ℝ} (ha : 0 ≤ a)
    (hl : m ^ 2 / 2 + 12 * k 8 * a * (k 0 * ratio k) ≤ m * l) :
    Test k l (2 * β k * a) θ t := by
  have hs := mul_pos (hk 8) (Growth.Y_pos hk)
  have hb := (coeff hk).2.2.1
  have hx : m / 2 ≤ l := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hl,mul_nonneg (mul_nonneg (hk 8).le ha) (mul_pos (hk 0) (coeff hk).1).le]
  have hy : 3 * k 8 * a * β k < (l - m / 4) * t := by
    apply lt_of_mul_lt_mul_left _ hm.le
    have hid : m * β k = 4 * k 0 * ratio k * t := by
      linarith only [congrArg (fun z => z * β k) hd,congrArg (fun z => t * z) (identities hk).2.2]
    linarith only [mul_le_mul_of_nonneg_right hl ht.le,mul_pos (sq_pos_of_pos hm) ht,
      congrArg (fun z => k 8 * a * z) hid]
  have hz : k 8 * (2 * β k * a) * (1 + θ) < (1 - θ) * ((l - m / 4) * t) := by
    have hn := mul_nonneg (mul_nonneg (hk 8).le ha) hb.le
    linarith only [mul_lt_mul_of_pos_left hy (show 0 < 1 - θ by linarith only [hu]),
      mul_le_mul_of_nonneg_left hu hn,hn]
  have hθ' : θ < 1 := by linarith only [hu]
  refine ⟨hθ,hθ',ht,ht',he,?_,?_⟩
  · apply hz.trans_le
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hθ'.le)
    linarith only [hd,mul_nonneg hs.le hθ,mul_le_mul_of_nonneg_left ht'
      (show 0 ≤ l - m / 4 by linarith only [hx,hm])]
  apply hz.trans_le
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hθ'.le)
  linarith only [mul_pos hm ht,mul_nonneg (add_pos (hk 9) (hk 10)).le (sub_nonneg.mpr he)]

theorem small_forcing (hk : ∀ i, 0 < k i) {U : ℝ} (hU : 0 < U)
    (hθ : 0 ≤ θ) (he : θ ≤ t) (ht : 2 * t ≤ β k) (d : State)
    (h : ∀ j, |row k θ d j| ≤ weight t j * U) :
    (1 - θ) * |β k * d 6| ≤ 2 * β k * (1 + θ) * U := by
  have hb := (coeff hk).2.2.1
  have hb' : β k ≤ 1 := by
    unfold β
    rw [div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith only [hk 9]
  have h₀ := h 0
  have h₂ := h 2
  have h₄ := h 4
  norm_num [weight] at h₀ h₂ h₄
  rw [← abs_of_pos (show 0 < 1 - θ by linarith only [he,ht,hb']),← abs_mul,output]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg hθ,
    abs_of_nonneg (sub_nonneg.mpr hb')]
  linarith only [mul_le_mul_of_nonneg_left h₀ hb.le,mul_le_mul_of_nonneg_left h₂ hθ,
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hb'),mul_le_mul_of_nonneg_right ht hU.le,
    mul_le_mul_of_nonneg_right he hU.le,mul_nonneg (mul_nonneg hb.le hθ) hU.le,
    mul_nonneg (mul_nonneg hb.le (hθ.trans he)) hU.le]


def tilt (k : Fin 11 → ℝ) (m : ℝ) (x : State) := exp (-(multiplier k m) * D k x)

/-- Changing the weight along each orbit replaces dilution by the
local loss computed from the phosphate balance. -/
theorem tilt_attract (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hs : 32 * k 8 * (R + E) ≤ m) (hr : 64 * k 8 * R ≤ m)
    (ha : m ≤ 2 * k 0 * ratio k) (y : State) (hy : Growth.PositiveSteady k m E R y)
    (htot : envzCons y = ![E, R]) (ho : y 6 = θ * Growth.Y k)
    (hθ : 0 ≤ θ) (hu : 16 * θ ≤ 1) (ht : 0 < t) (hb : 2 * t ≤ β k) (he : θ ≤ t)
    (hd : 4 * k 8 * Growth.Y k * t = m) : Attractor k m E R y := by
  intro S hS _ z hz
  have hw (j : Row) := weight_pos ht j
  have hp (x : State) : 0 < tilt k m x := exp_pos _
  have ht' : t ≤ 1 := by
    have hh : β k ≤ 1 := by
      unfold β
      rw [div_le_iff₀ (add_pos (hk 9) (hk 10))]
      linarith only [hk 9]
    linarith only [hb,hh]
  have aux (i : Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩
    (f := fun x => |tilt k m x * row k θ (x-y) i|)
    (show Continuous (fun x => |tilt k m x * row k θ (x-y) i|) by
      fin_cases i <;> norm_num [tilt,row,D,lift,H,A,Z,T,Cut.total] <;> fun_prop).continuousOn
  choose w hwS hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max
    (fun j => |tilt k m (w j) * row k θ (w j-y) j| / weight t j)
  let x := w i
  let U := |row k θ (x-y) i| / weight t i
  have htop (u : State) (hu : u ∈ S) (j : Row) :
      tilt k m u * |row k θ (u-y) j| ≤ tilt k m x * (weight t j * U) := by
    have h₁ := (div_le_div_of_nonneg_right (hmax j hu) (hw j).le).trans (hi j)
    dsimp only at h₁
    rw [div_le_iff₀ (hw j),abs_mul,abs_mul,abs_of_pos (hp u),abs_of_pos (hp (w i))] at h₁
    unfold U x
    exact h₁.trans_eq (by ring)
  have hclass (u : State) (hu : u ∈ S) : envzCons (u-y) = 0 := by
    rw [map_sub,hS.totals u hu,htot,sub_self]
  rcases le_or_gt U 0 with hU|hU
  · apply sub_eq_zero.mp
    apply injective hk (show θ < 1 by linarith only [hu]) _ (hclass z hz)
    intro j
    apply abs_nonpos_iff.mp
    apply nonpos_of_mul_nonpos_right _ (hp z)
    exact (htop z hz j).trans (mul_nonpos_of_nonneg_of_nonpos (hp x).le
      (mul_nonpos_of_nonneg_of_nonpos (hw j).le hU))
  have hrow (j) : |row k θ (x-y) j| ≤ weight t j * U :=
    le_of_mul_le_mul_left (htop x (hwS i) j) (hp x)
  have heq : |row k θ (x-y) i| = weight t i * U := (mul_div_cancel₀ _ (hw i).ne').symm
  have hn := hS.nonneg x (hwS i)
  have c := local_test hk hm hθ hu ht ht' he hd (hn 0) (loss_lower hk hm hs hr ha hS (hwS i))
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x (hwS i)
  have hloc : IsLocalMax (fun l => (tilt k m (g l) * row k θ (g l-y) i) ^ 2) 0 := by
    apply Filter.Eventually.of_forall
    intro l
    dsimp only
    rw [hg]
    exact sq_le_sq.mpr (hmax i (hcl l))
  have htlt : HasDerivAt (fun l => tilt k m (g l))
      (tilt k m (g 0) * (-(multiplier k m) * D k (velocity k m E R (g 0)))) 0 :=
    ((derivatives k (dg 0)).1.const_mul _).exp
  have hv := hloc.hasDerivAt_eq_zero ((htlt.mul (deriv k θ i ((dg 0).sub_const y))).pow 2)
  have hnz : row k θ (x-y) i ≠ 0 := abs_pos.mp (heq.symm ▸ mul_pos (hw i) hU)
  simp only [Pi.mul_apply,hg] at hv
  have hv' : row k θ (velocity k m E R x) i =
      multiplier k m * D k (velocity k m E R x) * row k θ (x-y) i := by
    have hv₁ := (mul_eq_zero.mp hv).resolve_left (by
      norm_num [(hp x).ne',hnz])
    apply mul_left_cancel₀ (hp x).ne'
    linarith only [hv₁]
  have hh := evolution (m := m) (E := E) (R := R) hk x y (hclass x (hwS i)) ho i
  dsimp only at hh
  rw [show velocity k m E R y = 0 from funext hy.2,sub_zero,hv'] at hh
  exfalso
  apply no_peak hk c (mul_nonneg (hk 5).le (hn 4)) (mul_pos (hk 5) (hy.1 3)).le
    hU _ hrow i heq (z := k 8 * x 0 * (β k * (x-y) 6))
  · rw [abs_mul,abs_of_nonneg (mul_nonneg (hk 8).le (hn 0))]
    linarith only [mul_le_mul_of_nonneg_left (small_forcing hk hU hθ he hb _ hrow)
      (mul_nonneg (hk 8).le (hn 0))]
  unfold loss
  linarith only [hh]


theorem tilted_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hs : 32 * k 8 * (R + E) ≤ m) (hr : 64 * k 8 * R ≤ m)
    (ha : m ≤ 2 * k 0 * ratio k) : Global k m E R := by
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  have htot := equilibrium_totals hm y hy.2
  have h₁ : y 4 + y 5 + y 6 + y 7 = R := congrFun htot 1
  have h₂ : y 6 ≤ R := by linarith only [h₁,hy.1 4,hy.1 5,hy.1 7]
  let θ := y 6 / Growth.Y k
  let t := m / (4 * k 8 * Growth.Y k)
  have hy' := Growth.Y_pos hk
  have hv := mul_pos (hk 8) hy'
  have hp := mul_pos (mul_pos (show (0:ℝ) < 4 by norm_num) (hk 8)) hy'
  have ht : 4 * k 8 * Growth.Y k * t = m := mul_div_cancel₀ _ hp.ne'
  have hθ : θ * Growth.Y k = y 6 := div_mul_cancel₀ _ hy'.ne'
  have hb : 2 * t ≤ β k := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ha,ht,(identities hk).2.2]
  have he : θ ≤ t := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [ht,hr,hm,congrArg (fun z => k 8 * z) hθ,
      mul_le_mul_of_nonneg_left h₂ (hk 8).le]
  have hu : 16 * θ ≤ 1 := by
    have hβ : β k ≤ 1 := by
      unfold β
      rw [div_le_iff₀ (add_pos (hk 9) (hk 10))]
      linarith only [hk 9]
    apply le_of_mul_le_mul_left _ hv
    linarith only [ha,hr,hm,congrArg (fun z => k 8 * z) hθ,
      mul_le_mul_of_nonneg_left h₂ (hk 8).le,(identities hk).2.2,
      mul_le_mul_of_nonneg_left hβ hv.le]
  exact global_of_attractor hk hm hE hR y hy
    (tilt_attract hk hm hs hr ha y hy htot hθ.symm (div_pos (hy.1 6) hy').le hu
      (div_pos hm hp) hb he ht)

end LeanTheory.CRN.Design.Critical.Copy.Center
