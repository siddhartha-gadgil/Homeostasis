/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyPropagation

/-! # Uniform convergence criterion for intermediate output levels -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Filter Set

variable {k : Fin 11 → ℝ} {θ m E R c l : ℝ} {S : Set State}

def deficit (k : Fin 11 → ℝ) (θ c : ℝ) (y x : State) (i : Row) :=
  weight θ i - c * row k θ (x-y) i

def speed (k : Fin 11 → ℝ) (θ c m E R : ℝ) (x : State) (i : Row) :=
  -(c * row k θ (velocity k m E R x) i)

def push (k : Fin 11 → ℝ) (c : ℝ) (y x : State) :=
  k 8 * x 0 * (c * (β k * (x-y) 6))

theorem signal_eq (k : Fin 11 → ℝ) (θ c : ℝ) (y x : State) :
    signal k θ (deficit k θ c y x) = (1 - θ) * (c * (β k * (x-y) 6)) := by
  have h := output k θ (x-y)
  dsimp only at h
  norm_num [signal,deficit,weight]
  simp only [Pi.sub_apply] at h
  linear_combination -c * h

theorem speed_eq (hk : ∀ i, 0 < k i) (y x : State) (hy : Growth.Steady k m E R y)
    (ht : envzCons (x - y) = 0) (ho : y 6 = θ * Growth.Y k) (i : Row) :
    let f := deficit k θ c y x
    speed k θ c m E R x i = field k θ 0 0 f i + push k c y x +
      m * (weight θ i - f i) + if i = 5 then k 5 * x 4 * (f 3 - f 5) +
        k 5 * y 3 * (1 - θ + f 4 - f 5) else 0 := by
  intro f
  have h := evolution (m := m) (E := E) (R := R) hk x y ht ho i
  dsimp only at h
  rw [show velocity k m E R y = 0 from funext hy,sub_zero] at h
  unfold speed
  rw [h]
  fin_cases i <;> norm_num [f,field,deficit,push,weight] <;> ring

theorem push_bound (hk : ∀ i, 0 < k i) (hl : 0 < l) (ht : 0 ≤ θ) (hu : θ ≤ 1 - l)
    (y x : State) (hn : 0 ≤ x 0) (he : x 0 ≤ E)
    (h : ∀ i, |c * row k θ (x - y) i| ≤ weight θ i) :
    |push k c y x| ≤ k 8 * E * (2 / l) := by
  have hb := (coeff hk).2.2.1
  have hb' : β k ≤ 1 := by
    rw [β,div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith [hk 9]
  have h₀ := h 0
  have h₂ := h 2
  have h₄ := h 4
  norm_num [weight] at h₀ h₂ h₄
  have hs : |signal k θ (deficit k θ c y x)| ≤ 2 := by
    norm_num [signal,deficit,weight]
    apply (abs_add_le _ _).trans
    apply (add_le_add_left (abs_sub _ _) _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg ht,
      abs_of_nonneg (sub_nonneg.mpr hb')]
    linarith only [mul_le_mul_of_nonneg_left h₀ hb.le,mul_le_mul_of_nonneg_left h₂ ht,
      mul_le_mul_of_nonneg_left (h₄.trans (by linarith : θ ≤ 1)) (sub_nonneg.mpr hb'),hu,hl]
  rw [signal_eq,abs_mul,abs_of_pos (show 0 < 1 - θ by linarith)] at hs
  rw [push,abs_mul,abs_of_nonneg (mul_nonneg (hk 8).le hn)]
  apply mul_le_mul (mul_le_mul_of_nonneg_left he (hk 8).le) _ (abs_nonneg _)
    (mul_nonneg (hk 8).le (hn.trans he))
  rw [le_div_iff₀ hl,mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith : l ≤ 1 - θ) (abs_nonneg _)).trans hs

theorem error_bound (hk : ∀ i, 0 < k i) (hl : 0 < l) (ht : 0 < θ) (hu : θ ≤ 1 - l)
    (hm : 0 < m) (y x : State) (hn : 0 ≤ x 0) (he : x 0 ≤ E)
    (h : ∀ i, |c * row k θ (x - y) i| ≤ weight θ i) (i : Row) :
    |push k c y x + m * (weight θ i - deficit k θ c y x i)| ≤ k 8 * E * (2 / l) + m := by
  rw [deficit,sub_sub_cancel]
  apply (abs_add_le _ _).trans
  apply add_le_add (push_bound hk hl ht.le hu y x hn he h)
  rw [abs_mul,abs_of_pos hm]
  apply mul_le_of_le_one_right hm.le
  apply (h i).trans
  unfold weight
  split <;> linarith


def Restoring (k : Fin 11 → ℝ) (l r : ℝ) :=
  ∀ {θ ε S f d}, Box k θ ε S f d → 0 < θ → θ ≤ 1 - l →
    ε ≤ r * θ → ∀ x ∈ S, Peak k θ ε (f x) → 0 < signal k θ (f x)

theorem Restoring.update {r : ℝ} (p : Restoring k l r) (b : ℝ) :
    Restoring (Function.update k 5 b) l r := by
  intro θ ε S f d h ht hu he x hx hp
  exact p (show Box k θ ε S f d from
    ⟨h.low,h.high,h.error,h.compact,h.cont,h.path,h.bound,h.approx⟩) ht hu he x hx hp

theorem exclude {r : ℝ} (hk : ∀ i, 0 < k i) (hl : 0 < l) (ht : 0 < θ) (hu : θ ≤ 1 - l)
    (hm : 0 < m) (p : Restoring k l r) (hr : k 8 * E * (2 / l) + m ≤ r * θ)
    (y : State) (hy : Growth.PositiveSteady k m E R y) (ho : y 6 = θ * Growth.Y k)
    (hS : Core k m E R S) (h : ∀ u ∈ S, ∀ i, |c * row k θ (u - y) i| ≤ weight θ i)
    (x : State) (hx : x ∈ S) (i : Row) (hi : deficit k θ c y x i = 0)
    (hd : speed k θ c m E R x i = 0) : False := by
  let ε := k 8 * E * (2 / l) + m
  let f := deficit k θ c y
  let d := speed k θ c m E R
  have hθ := ht
  have hθ' : θ < 1 := by linarith
  have he (u) (hz : u ∈ S) (j) : |push k c y u + m * (weight θ j - f u j)| ≤ ε := by
    have hn := hS.nonneg u hz
    have ht' : u 0 + u 1 + u 2 + u 3 + u 5 + u 7 = E := congrFun (hS.totals _ hz) 0
    exact error_bound hk hl hθ hu hm y u (hn 0)
      (by linarith only [ht',hn 1,hn 2,hn 3,hn 5,hn 7]) (h u hz) j
  have eqn (u) (hz : u ∈ S) (j) := speed_eq (c := c) hk y u hy.2
    (by rw [map_sub,hS.totals _ hz,equilibrium_totals hm y hy.2,sub_self]) ho j
  have box : Box k θ ε S f d := by
    refine ⟨hθ.le,hθ'.le,(abs_nonneg _).trans (he x hx i),hS.compact,?_,?_,?_,?_⟩
    · intro j
      fin_cases j <;> norm_num [f,deficit,row,D,lift,H,A,Z,T,Cut.total] <;> fun_prop
    · intro u hz
      obtain ⟨g,hg,hc,dg⟩ := hS.lift u hz
      refine ⟨g,hg,hc,?_⟩
      intro j
      have hh := deriv k θ j ((dg 0).sub_const y)
      rw [hg] at hh
      exact (hh.const_mul c).const_sub _
    · intro u hz j
      have hw : weight θ j ≤ 1 := by unfold weight; split <;> linarith
      obtain ⟨ha,hb⟩ := abs_le.mp (h u hz j)
      unfold f deficit
      constructor <;> linarith
    intro u hz j hj
    have hh := eqn u hz j
    simp only [hj,ite_false,add_zero] at hh
    unfold d f
    rw [hh,add_assoc,add_sub_cancel_left]
    exact he u hz j
  have hv : 0 ≤ if i = 5 then k 5 * x 4 * (f x 3 - f x 5) +
      k 5 * y 3 * (1 - θ + f x 4 - f x 5) else 0 := by
    split
    · rename_i h₅
      have h₀ : f x 5 = 0 := h₅ ▸ (show f x i = 0 from hi)
      rw [h₀,sub_zero,sub_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (hk 5).le (hS.nonneg x hx 4))
        (box.bound x hx 3).1) (mul_nonneg (mul_pos (hk 5) (hy.1 3)).le
          (add_nonneg (sub_pos.mpr hθ').le (box.bound x hx 4).1))
    exact le_rfl
  have hh := eqn x hx i
  dsimp only at hh
  have he' := (abs_le.mp (he x hx i)).1
  unfold f at hv he'
  have hp : Peak k θ ε (f x) := ⟨i,hi,by unfold f; linarith only [hv,hh,hd,he']⟩
  have hs := p box ht hu hr x hx hp
  unfold f at hs
  rw [signal_eq] at hs
  have hpush : 0 ≤ push k c y x := mul_nonneg
    (mul_nonneg (hk 8).le (hS.nonneg x hx 0))
    (pos_of_mul_pos_right hs (sub_pos.mpr hθ').le).le
  have hn : 0 ≤ field k θ 0 0 (f x) i := by
    have hb (j) := (box.bound x hx j).1
    change f x i = 0 at hi
    obtain ⟨ha,hτ,_⟩ := coeff hk
    have h₀ := hk 0
    have h₁ := hk 1
    have h₂ := hk 2
    have h₃ := hk 3
    have h₄ := hk 4
    have h₆ := hk 6
    have h₇ := hk 7
    have h₈ := hk 8
    have h₉ := hk 9
    have h₁₀ := hk 10
    have hY := Growth.Y_pos hk
    have b₀ := hb 0
    have b₁ := hb 1
    have b₂ := hb 2
    have b₃ := hb 3
    have b₄ := hb 4
    have b₅ := hb 5
    fin_cases i <;> norm_num at hi <;> norm_num [field,hi] <;> positivity
  unfold f at hn
  rw [hi,sub_zero] at hh
  linarith only [hn,hv,hh,hd,hpush,mul_pos hm (weight_pos hθ i)]


theorem interior_attract {r : ℝ} (hk : ∀ i, 0 < k i) (hl : 0 < l) (ht : 0 < θ)
    (hu : θ ≤ 1 - l) (hm : 0 < m) (p : Restoring k l r)
    (hr : k 8 * E * (2 / l) + m ≤ r * θ)
    (y : State) (hy : Growth.PositiveSteady k m E R y)
    (ho : y 6 = θ * Growth.Y k) : Attractor k m E R y := by
  have hθ := ht
  have hθ' : θ < 1 := by linarith
  have htot := equilibrium_totals hm y hy.2
  intro S hS _ z hz
  have aux (i : Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩
    (f := fun x => |row k θ (x-y) i|) (show Continuous (fun x => |row k θ (x-y) i|) by
      fin_cases i <;> norm_num [row,D,lift,H,A,Z,T,Cut.total] <;> fun_prop).continuousOn
  choose w hw hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => |row k θ (w j-y) j| / weight θ j)
  let x := w i
  let U := |row k θ (x-y) i| / weight θ i
  have hu (u) (hu : u ∈ S) (j : Row) : |row k θ (u-y) j| ≤ weight θ j * U := by
    apply le_trans (show |row k θ (u-y) j| ≤ |row k θ (w j-y) j| from hmax j hu)
    rw [mul_comm,← div_le_iff₀ (weight_pos hθ j)]
    exact hi j
  have ht' (u) (hu : u ∈ S) : envzCons (u-y) = 0 := by
    rw [map_sub,hS.totals u hu,htot,sub_self]
  rcases le_or_gt U 0 with hU|hU
  · apply sub_eq_zero.mp
    apply injective hk hθ' _ (ht' z hz)
    intro j
    exact abs_nonpos_iff.mp ((hu z hz j).trans
      (mul_nonpos_of_nonneg_of_nonpos (weight_pos hθ _).le hU))
  have heq : |row k θ (x-y) i| = weight θ i * U :=
    (mul_div_cancel₀ _ (weight_pos hθ i).ne').symm
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x (hw i)
  have hloc : IsLocalMax (fun l => row k θ (g l-y) i ^ 2) 0 := by
    apply Eventually.of_forall
    intro l
    dsimp only
    rw [hg]
    exact sq_le_sq.mpr (hmax i (hcl l))
  have hd := hloc.hasDerivAt_eq_zero ((deriv k θ i ((dg 0).sub_const y)).pow 2)
  rw [hg] at hd
  have hnz : row k θ (x-y) i ≠ 0 := abs_pos.mp (heq.symm ▸ mul_pos (weight_pos hθ i) hU)
  norm_num [hnz] at hd
  let c := weight θ i / row k θ (x-y) i
  have hc : |c| * U = 1 := by
    unfold c
    rw [abs_div,abs_of_pos (weight_pos hθ i),div_mul_eq_mul_div,← heq]
    exact div_self (abs_ne_zero.mpr hnz)
  have hb (u) (hu' : u ∈ S) (j) : |c * row k θ (u-y) j| ≤ weight θ j := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (hu u hu' j) (abs_nonneg c)).trans
    rw [mul_left_comm,hc,mul_one]
  have hi : deficit k θ c y x i = 0 := by
    rw [deficit,show c = _ from rfl,div_mul_cancel₀ _ hnz,sub_self]
  have hv : speed k θ c m E R x i = 0 := by rw [speed,hd,mul_zero,neg_zero]
  exact (exclude hk hl ht ‹θ ≤ 1 - l› hm p hr y hy ho hS hb x (hw i) i hi hv).elim

/-- One sensor cutoff works for every positive growth rate, regulator total
and transfer binding rate whose equilibrium output fraction lies in the
specified range. The allowed sensor abundance scales with the output fraction. -/
theorem interior_global (hk : ∀ i, 0 < k i) (hl : 0 < l) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ b E R m θ : ℝ, 0 < b → 0 < E → E < ρ * θ → 0 < R → 0 < m →
      0 < θ → θ ≤ 1 - l → ∀ y : State,
      Growth.PositiveSteady (Function.update k 5 b) m E R y →
      y 6 = θ * Growth.Y k → Global (Function.update k 5 b) m E R := by
  obtain ⟨r,hr,h⟩ := peak_sign hk hl
  have hp : Restoring k l r := h
  have hs := Growth.Y_pos hk
  have hg : 0 < gain k := lt_max_of_lt_left (by norm_num)
  have hf : 0 < supply k := div_pos (mul_pos (hk 2) (hk 4))
    (add_pos (add_pos (hk 2) (hk 3)) (hk 4))
  have hd := hk 8
  have hc : 0 < slope k := by unfold slope; positivity
  have hL : 0 < k 8 * (2 / l) + slope k := by positivity
  refine ⟨r / (k 8 * (2 / l) + slope k),div_pos hr hL,?_⟩
  intro b E R m θ hb hE he hR hm ht hu y hy ho
  let j := Function.update k 5 b
  have hj : ∀ i, 0 < j i := by
    intro i
    by_cases hi : i = 5
    · simpa [j,hi] using hb
    simpa [j,hi] using hk i
  rcases le_total (slope k * E) m with ha|ha
  · exact linear_global hj hE hR ha
  rw [div_mul_eq_mul_div,lt_div_iff₀ hL] at he
  have hsmall : k 8 * E * (2 / l) + m ≤ r * θ := by linarith only [he,ha]
  exact global_of_attractor hj hm hE hR y hy
    (interior_attract hj hl ht hu hm (hp.update b) hsmall y hy ho)

end LeanTheory.CRN.Design.Critical.Copy.Center
