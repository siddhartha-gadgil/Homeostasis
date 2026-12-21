/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCopyUniform

/-! # Coordinates centered at a subthreshold equilibrium output -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R θ t U : ℝ}

/-- Translate the lifted coordinates and scale by the distance from threshold. -/
def row (k : Fin 11 → ℝ) (θ : ℝ) (d : State) (i : Row) :=
  D k d + (1 - θ) * (lift k d i - A k d) - if i = 4 then (1 - θ) * D k d else 0

def field (k : Fin 11 → ℝ) (θ g v : ℝ) (X : Rows) : Rows :=
  ![k 7 * (X 5 - X 0),
    k 1 * (X 2 - X 1) + k 2 * τ k * (X 3 - X 1) + k 1 * ratio k * (X 0 - X 1),
    k 0 * (X 1 - X 2) + k 8 * Growth.Y k * (X 4 - θ * X 2),
    (k 3 + k 4) * (X 1 - X 3),
    (k 9 + k 10) * (θ * X 2 - X 4),
    g * (X 3 - X 5) + v * (X 4 - X 5) + k 6 * (X 0 - X 5)]

theorem evolution (hk : ∀ i, 0 < k i) (x y : State) (ht : envzCons (x - y) = 0)
    (hy : y 6 = θ * Growth.Y k) (i : Row) :
    let d := x-y
    let u := velocity k m E R x - velocity k m E R y
    let X := row k θ d
    row k θ u i = field k θ (k 5 * x 4) (k 5 * y 3) X i -
      k 8 * x 0 * (β k * d 6) - m * X i := by
  intro d u X
  obtain ⟨hd,hr⟩ := lift_eq (m := m) (E := E) (R := R) hk x y ht
  have hs := (identities hk).2.2
  have hf : feedback k x y = (1 - θ) * (k 0 * ratio k * d 0) -
      k 8 * x 0 * (β k * d 6) := by
    simp only [feedback,d,Pi.sub_apply,hy,← hs]
    ring
  have hu : A k u = k 0 * ratio k * d 0 - k 7 * d 5 - m * A k d := by
    have h := hr 2
    norm_num [flow,lift,H] at h
    change A k u = k 0 * (Z k d - A k d) + -(k 8 * Growth.Y k *
      (β k * d 7)) - k 7 * d 5 - m * A k d at h
    rw [h]
    unfold A
    linear_combination -d 7 * hs
  change D k u = feedback k x y - m * D k d at hd
  change ∀ j, lift k u j = flow k _ _ (D k d) _ (lift k d) j - k 7 * d 5 -
    m * lift k d j at hr
  unfold X row
  rw [hd,hu,hr i,hf]
  fin_cases i <;> norm_num [field,flow,lift,H] <;> ring

theorem output (k : Fin 11 → ℝ) (θ : ℝ) (d : State) :
    let X := row k θ d
    (1 - θ) * (β k * d 6) = β k * X 0 - θ * X 2 + (1 - β k) * X 4 := by
  norm_num [row,lift,D,Cut.total,H]
  ring

theorem injective (hk : ∀ i, 0 < k i) (hθ : θ < 1) (d : State)
    (ht : envzCons d = 0) (hz : ∀ i, row k θ d i = 0) : d = 0 := by
  have hd := hz 2
  norm_num [row,lift] at hd
  apply zero hk d ht _ hd
  have h (i : Row) : lift k d i = A k d := by
    have h' := hz i
    simp only [row,hd,mul_zero,ite_self,sub_zero,zero_add] at h'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (sub_pos.mpr hθ).ne')
  intro i j
  rw [h,h]

theorem deriv (k : Fin 11 → ℝ) (θ : ℝ) (i : Row) {u : ℝ → State} {v : State} {s : ℝ}
    (h : HasDerivAt u v s) :
    HasDerivAt (fun l => row k θ (u l) i) (row k θ v i) s := by
  obtain ⟨hd,hl⟩ := derivatives k h
  have ha : HasDerivAt (fun l => A k (u l)) (A k v) s := hl 2
  have he := hd.add (((hl i).sub ha).const_mul (1 - θ))
  by_cases hi : i = 4
  · simpa only [row,hi] using! he.sub (hd.const_mul (1 - θ))
  simpa only [row,hi,ite_false,sub_zero] using! he


def weight (t : ℝ) (i : Row) : ℝ := if i = 4 then t else 1

theorem weight_pos (h : 0 < t) (i : Row) : 0 < weight t i := by
  unfold weight
  split <;> positivity

/-- The common forcing can be absorbed by dilution and the relaxation of row four. -/
structure Test (k : Fin 11 → ℝ) (m E θ t : ℝ) : Prop where
  low : 0 ≤ θ
  below : θ < 1
  pos : 0 < t
  le : t ≤ 1
  extra : θ ≤ t
  ordinary : k 8 * E * (1 + θ) < (1 - θ) * (m - k 8 * Growth.Y k * (t - θ))
  removal : k 8 * E * (1 + θ) < (1 - θ) * (m * t + (k 9 + k 10) * (t - θ))

theorem forcing (hk : ∀ i, 0 < k i) (c : Test k m E θ t) (d : State)
    (h : ∀ j, |row k θ d j| ≤ weight t j * U) (hU : 0 < U) :
    (1 - θ) * |β k * d 6| ≤ (1 + θ) * U := by
  have hb := (coeff hk).2.2.1
  have hb' : β k ≤ 1 := by
    rw [β,div_le_iff₀ (add_pos (hk 9) (hk 10))]
    linarith [hk 9]
  have h₀ := h 0
  have h₂ := h 2
  have h₄ := h 4
  norm_num [weight] at h₀ h₂ h₄
  rw [← abs_of_pos (sub_pos.mpr c.below),← abs_mul,output]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hb,abs_of_nonneg c.low,
    abs_of_nonneg (sub_nonneg.mpr hb')]
  linarith only [mul_le_mul_of_nonneg_left h₀ hb.le,mul_le_mul_of_nonneg_left h₂ c.low,
    mul_le_mul_of_nonneg_left (h₄.trans (mul_le_of_le_one_left hU.le c.le))
      (sub_nonneg.mpr hb')]

theorem strict (hk : ∀ i, 0 < k i) (c : Test k m E θ t) {g v z : ℝ}
    (hg : 0 ≤ g) (hv : 0 ≤ v) (hU : 0 < U) (X : Rows)
    (h : ∀ j, X j ≤ weight t j * U) (i : Row) (hi : X i = weight t i * U)
    (hz : (1 - θ) * z ≤ k 8 * E * (1 + θ) * U) :
    field k θ g v X i + z < m * X i := by
  have h₁ : z < (m - k 8 * Growth.Y k * (t - θ)) * U := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr c.below).le
    linarith only [hz,mul_lt_mul_of_pos_right c.ordinary hU]
  have h₂ : z < (m * t + (k 9 + k 10) * (t - θ)) * U := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr c.below).le
    linarith only [hz,mul_lt_mul_of_pos_right c.removal hU]
  have h₃ : z < m * U := by
    linarith only [h₁,mul_nonneg (mul_nonneg (mul_pos (hk 8)
      (Growth.Y_pos hk)).le (sub_nonneg.mpr c.extra)) hU.le]
  have hu (j : Row) : X j ≤ U := (h j).trans (mul_le_of_le_one_left hU.le (by
    unfold weight
    split
    · exact c.le
    · exact le_rfl))
  have hn (j : Row) (a : ℝ) (ha : 0 ≤ a) := mul_nonpos_of_nonneg_of_nonpos ha
    (sub_nonpos.mpr (hu j))
  fin_cases i <;> norm_num [weight] at hi <;> norm_num [field,hi]
  · exact lt_of_le_of_lt (add_le_of_nonpos_left (hn 5 _ (hk 7).le)) h₃
  · linarith only [h₃,hn 2 _ (hk 1).le,hn 3 _ (mul_pos (hk 2) (coeff hk).2.1).le,
      hn 0 _ (mul_pos (hk 1) (coeff hk).1).le]
  · linarith only [h₁,hn 1 _ (hk 0).le,mul_le_mul_of_nonneg_left
      (show X 4 ≤ t * U from h 4) (mul_pos (hk 8) (Growth.Y_pos hk)).le]
  · linarith only [h₃,hn 1 _ (add_pos (hk 3) (hk 4)).le]
  · linarith only [h₂,hn 2 _ (mul_nonneg (add_pos (hk 9) (hk 10)).le c.low)]
  · linarith only [h₃,hn 3 _ hg,hn 4 _ hv,hn 0 _ (hk 6).le]


theorem no_peak (hk : ∀ i, 0 < k i) (c : Test k m E θ t) {g v z : ℝ}
    (hg : 0 ≤ g) (hv : 0 ≤ v) (hU : 0 < U) (X : Rows)
    (h : ∀ j, |X j| ≤ weight t j * U) (i : Row) (hi : |X i| = weight t i * U)
    (hz : (1 - θ) * |z| ≤ k 8 * E * (1 + θ) * U)
    (he : field k θ g v X i - z - m * X i = 0) : False := by
  have hb := sub_pos.mpr c.below
  rcases le_total 0 (X i) with hp|hp
  · rw [abs_of_nonneg hp] at hi
    have hh := strict hk c hg hv hU X (fun j => (le_abs_self _).trans (h j)) i hi
      ((mul_le_mul_of_nonneg_left (neg_le_abs z) hb.le).trans hz)
    linarith
  rw [abs_of_nonpos hp] at hi
  have hh := strict hk c hg hv hU (-X) (fun j => (neg_le_abs _).trans (h j)) i hi
    ((mul_le_mul_of_nonneg_left (le_abs_self z) hb.le).trans hz)
  have hf : field k θ g v (-X) i = -field k θ g v X i := by
    fin_cases i <;> norm_num [field] <;> ring
  rw [hf,Pi.neg_apply] at hh
  linarith

theorem attract_bound {B : ℝ} (hk : ∀ i, 0 < k i) (c : Test k m B θ t)
    (hb : ∀ S, Core k m E R S → ∀ x ∈ S, x 0 ≤ B)
    (y : State) (hy : Growth.PositiveSteady k m E R y) (ht : envzCons y = ![E, R])
    (ho : y 6 = θ * Growth.Y k) : Attractor k m E R y := by
  intro S hS _ z hz
  have aux (i : Row) := hS.compact.exists_isMaxOn ⟨z,hz⟩
    (f := fun x => |row k θ (x-y) i|) (show Continuous (fun x => |row k θ (x-y) i|) by
      fin_cases i <;> norm_num [row,D,lift,H,A,Z,T,Cut.total] <;> fun_prop).continuousOn
  choose w hw hmax using aux
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => |row k θ (w j-y) j| / weight t j)
  let x := w i
  let U := |row k θ (x-y) i| / weight t i
  have hu (u) (hu : u ∈ S) (j : Row) : |row k θ (u-y) j| ≤ weight t j * U := by
    apply le_trans (show |row k θ (u-y) j| ≤ |row k θ (w j-y) j| from hmax j hu)
    rw [mul_comm,← div_le_iff₀ (weight_pos c.pos j)]
    exact hi j
  have ht' (u) (hu : u ∈ S) : envzCons (u-y) = 0 := by
    rw [map_sub,hS.totals u hu,ht,sub_self]
  rcases le_or_gt U 0 with hU|hU
  · apply sub_eq_zero.mp
    apply injective hk c.below _ (ht' z hz)
    intro j
    exact abs_nonpos_iff.mp ((hu z hz j).trans
      (mul_nonpos_of_nonneg_of_nonpos (weight_pos c.pos _).le hU))
  have heq : |row k θ (x-y) i| = weight t i * U :=
    (mul_div_cancel₀ _ (weight_pos c.pos i).ne').symm
  have hn := hS.nonneg x (hw i)
  have ha := hb S hS x (hw i)
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x (hw i)
  have hloc : IsLocalMax (fun l => row k θ (g l-y) i ^ 2) 0 := by
    apply Eventually.of_forall
    intro l
    dsimp only
    rw [hg]
    exact sq_le_sq.mpr (hmax i (hcl l))
  have hd := hloc.hasDerivAt_eq_zero ((deriv k θ i ((dg 0).sub_const y)).pow 2)
  rw [hg] at hd
  have hnz : row k θ (x-y) i ≠ 0 := abs_pos.mp (heq.symm ▸ mul_pos (weight_pos c.pos i) hU)
  norm_num [hnz] at hd
  have hh := evolution (m := m) (E := E) (R := R) hk x y (ht' x (hw i)) ho i
  dsimp only at hh
  rw [show velocity k m E R y = 0 from funext hy.2,sub_zero,hd] at hh
  apply (no_peak hk c (mul_nonneg (hk 5).le (hn 4)) (mul_pos (hk 5) (hy.1 3)).le
    hU _ (hu x (hw i)) i heq _ hh.symm).elim
  rw [abs_mul,abs_of_nonneg (mul_nonneg (hk 8).le (hn 0)),← mul_assoc,
    mul_comm (1 - θ),mul_assoc,mul_assoc (k 8 * B)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha (hk 8).le)
    (forcing hk c _ (hu x (hw i)) hU)
    (mul_nonneg (sub_pos.mpr c.below).le (abs_nonneg _))
    (mul_nonneg (hk 8).le ((hn 0).trans ha))

theorem attract (hk : ∀ i, 0 < k i) (c : Test k m E θ t)
    (y : State) (hy : Growth.PositiveSteady k m E R y) (ht : envzCons y = ![E, R])
    (ho : y 6 = θ * Growth.Y k) : Attractor k m E R y := by
  apply attract_bound hk c _ y hy ht ho
  intro S hS x hx
  have hn := hS.nonneg x hx
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  linarith only [he,hn 1,hn 2,hn 3,hn 5,hn 7]

end LeanTheory.CRN.Design.Critical.Copy.Center
