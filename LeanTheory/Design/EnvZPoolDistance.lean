/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZSubcritical

/-! # Two total variation distances for the sensor and regulator pools -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {E R m : ℝ} {S : Set State}

def TV (d : State) := envzCons (mag d)

def sgn (d : State) (i : Fin 8) : ℝ := if d i < 0 then -1 else 1

theorem sign_eq (d : State) (i : Fin 8) : sgn d i * d i = |d i| := by
  unfold sgn
  split
  · rw [abs_of_neg (by assumption),neg_one_mul]
  · rw [abs_of_nonneg (le_of_not_gt (by assumption)),one_mul]

theorem sign_le (d : State) (i j : Fin 8) : sgn d i * d j ≤ |d j| := by
  unfold sgn
  split
  · rw [neg_one_mul]; exact neg_le_abs _
  · rw [one_mul]; exact le_abs_self _

theorem half_pool (d : State) (ht : envzCons d = 0) :
    2 * |d 0| ≤ TV d 0 ∧ 2 * |d 3| ≤ TV d 0 ∧
    2 * |d 4| ≤ TV d 1 ∧ 2 * |d 6| ≤ TV d 1 := by
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun ht 0
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun ht 1
  norm_num [TV,envzCons,mag]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    rw [two_mul,← le_sub_iff_add_le,abs_le]
    constructor
    all_goals linarith only [he,hr,le_abs_self (d 0),le_abs_self (d 1),le_abs_self (d 2),
      le_abs_self (d 3),le_abs_self (d 4),le_abs_self (d 5),le_abs_self (d 6),le_abs_self (d 7),
      neg_le_abs (d 0),neg_le_abs (d 1),neg_le_abs (d 2),neg_le_abs (d 3),neg_le_abs (d 4),
      neg_le_abs (d 5),neg_le_abs (d 6),neg_le_abs (d 7)]

private theorem edge (d : State) (i j : Fin 8) {a : ℝ} (ha : 0 ≤ a) :
    (sgn d j - sgn d i) * (a * d i) ≤ 0 := by
  linarith only [mul_le_mul_of_nonneg_left (sign_le d j i) ha,
    congrArg (fun z => a * z) (sign_eq d i)]

private theorem cross (d : State) (i j l : Fin 8) {a M : ℝ} (ha : 0 ≤ a)
    (h : 2 * |d l| ≤ M) :
    (sgn d j - sgn d i) * (a * d l) ≤ a * M := by
  have hl : -sgn d i * d l ≤ |d l| := by
    unfold sgn
    split
    · rw [neg_neg,one_mul]; exact le_abs_self _
    · rw [neg_one_mul]; exact neg_le_abs _
  linarith only [mul_le_mul_of_nonneg_left (sign_le d j l) ha,
    mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left h ha]

def P (k : Fin 11 → ℝ) (y : State) := k 5 * y 3 + k 8 * y 0
def Q (k : Fin 11 → ℝ) (y : State) := k 5 * y 4 + k 8 * y 6


theorem variation (hk : ∀ i, 0 < k i) (x y : State) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) (ht : envzCons (x - y) = 0) :
    let d := x-y
    let v := velocity k m E R x - velocity k m E R y
    envzCons (touch d v) 0 ≤ P k y * TV d 1 - m * TV d 0 ∧
    envzCons (touch d v) 1 ≤ Q k y * TV d 0 - m * TV d 1 := by
  intro d v
  have he : touch d v = (fun i => sgn d i * v i) - m • mag d +
      m • (fun i => sgn d i * d i) := by
    funext i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mag,sign_eq,
      sub_add_cancel]
    unfold touch sgn
    split <;> ring
  have h (i) : touch d v i =
      sgn d i * (envzNet.massActionField k x i - envzNet.massActionField k y i) -
      m * |d i| := by
    rw [he]
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mag]
    unfold v velocity d
    simp only [Pi.sub_apply]
    ring
  obtain ⟨h₀,h₃,h₄,h₆⟩ := half_pool d ht
  have hp : k 5 * x 3 * x 4 - k 5 * y 3 * y 4 =
      k 5 * x 4 * d 3 + k 5 * y 3 * d 4 := by simp [d]; ring
  have ha : k 8 * x 0 * x 6 - k 8 * y 0 * y 6 =
      k 8 * x 6 * d 0 + k 8 * y 0 * d 6 := by simp [d]; ring
  have hp' : k 5 * x 3 * x 4 - k 5 * y 3 * y 4 =
      k 5 * x 3 * d 4 + k 5 * y 4 * d 3 := by simp [d]; ring
  have ha' : k 8 * x 0 * x 6 - k 8 * y 0 * y 6 =
      k 8 * x 0 * d 6 + k 8 * y 6 * d 0 := by simp [d]; ring
  have right (i) : x i = y i + d i := by simp [d]
  have hv (i) : envzCons (touch d v) i = envzCons
      (fun j => sgn d j * (envzNet.massActionField k x j - envzNet.massActionField k y j)) i -
      m * TV d i := by
    have hw : touch d v = (fun j => sgn d j *
        (envzNet.massActionField k x j - envzNet.massActionField k y j)) - m • mag d := funext h
    rw [hw,map_sub,map_smul]
    rfl
  rw [hv,hv,sub_le_sub_iff_right,sub_le_sub_iff_right]
  constructor
  · norm_num [envzCons,envz_field,P]
    linear_combination
      edge d 0 1 (hk 0).le + edge d 1 0 (hk 1).le + edge d 1 2 (hk 2).le +
      edge d 2 1 (hk 3).le + edge d 2 3 (hk 4).le + edge d 5 3 (hk 6).le +
      edge d 5 1 (hk 7).le + edge d 7 0 (hk 9).le + edge d 7 0 (hk 10).le +
      edge d 3 5 (mul_nonneg (hk 5).le (hx 4)) + edge d 0 7 (mul_nonneg (hk 8).le (hx 6)) +
      cross d 3 5 4 (mul_nonneg (hk 5).le (hy 3)) h₄ +
      cross d 0 7 6 (mul_nonneg (hk 8).le (hy 0)) h₆ +
      (sgn d 5 - sgn d 3) * hp + (sgn d 7 - sgn d 0) * ha +
      ((sgn d 1 - sgn d 0) * k 0) * right 0 +
      ((sgn d 0 - sgn d 1) * k 1 + (sgn d 2 - sgn d 1) * k 2) * right 1 +
      ((sgn d 1 - sgn d 2) * k 3 + (sgn d 3 - sgn d 2) * k 4) * right 2 +
      ((sgn d 3 - sgn d 5) * k 6 + (sgn d 1 - sgn d 5) * k 7) * right 5 +
      ((sgn d 0 - sgn d 7) * (k 9 + k 10)) * right 7
  · norm_num [envzCons,envz_field,Q]
    linear_combination
      edge d 5 4 (hk 6).le + edge d 5 6 (hk 7).le + edge d 7 6 (hk 9).le +
      edge d 7 4 (hk 10).le + edge d 4 5 (mul_nonneg (hk 5).le (hx 3)) +
      edge d 6 7 (mul_nonneg (hk 8).le (hx 0)) +
      cross d 4 5 3 (mul_nonneg (hk 5).le (hy 4)) h₃ +
      cross d 6 7 0 (mul_nonneg (hk 8).le (hy 6)) h₀ +
      (sgn d 5 - sgn d 4) * hp' + (sgn d 7 - sgn d 6) * ha' +
      ((sgn d 4 - sgn d 5) * k 6 + (sgn d 6 - sgn d 5) * k 7) * right 5 +
      ((sgn d 6 - sgn d 7) * k 9 + (sgn d 4 - sgn d 7) * k 10) * right 7


theorem max_tv (hS : Core k m E R S) (hne : S.Nonempty) (y : State)
    (hy : Growth.Steady k m E R y) (i : Fin 2) :
    ∃ x ∈ S, (∀ u ∈ S, TV (u-y) i ≤ TV (x-y) i) ∧
      envzCons (touch (x-y) (velocity k m E R x - velocity k m E R y)) i = 0 := by
  let L := (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).comp
    envzCons.toContinuousLinearMap
  have hc : Continuous (fun x => L (mag (x-y))) := by unfold mag; fun_prop
  obtain ⟨x,hx,hmax⟩ := hS.compact.exists_isMaxOn hne hc.continuousOn
  refine ⟨x,hx,fun u hu => hmax hu,?_⟩
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x hx
  have he : IsLocalMax (fun t => L (touch (x-y) (g t-y))) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg,touch_self]
    apply le_trans _ (show L (mag (g t-y)) ≤ L (mag (x-y)) from hmax (hcl t))
    change envzCons (touch (x-y) (g t-y)) i ≤ envzCons (mag (g t-y)) i
    have hh := touch_le (x-y) (g t-y)
    fin_cases i <;> norm_num [envzCons] <;>
      linarith only [hh 0,hh 1,hh 2,hh 3,hh 4,hh 5,hh 6,hh 7]
  have hd : HasDerivAt (fun t => touch (x-y) (g t-y))
      (touch (x-y) (velocity k m E R x - velocity k m E R y)) 0 := by
    rw [show velocity k m E R y = 0 from funext hy,sub_zero]
    have h := (dg 0).sub_const y
    rw [hg] at h
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hh : x j - y j < 0
    · simpa only [touch,hh,↓reduceIte,Pi.sub_apply] using! (hasDerivAt_pi.mp h j).neg
    · simpa only [touch,hh,↓reduceIte,Pi.sub_apply] using! hasDerivAt_pi.mp h j
  exact he.hasDerivAt_eq_zero (L.hasFDerivAt.comp_hasDerivAt 0 hd)

/-- A two-pool contraction test using equilibrium concentrations. -/
theorem pool_test (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (y : State) (hy : Growth.PositiveSteady k m E R y) (ht : envzCons y = ![E, R])
    (hb : P k y * Q k y < m ^ 2) : Attractor k m E R y := by
  intro S hS _ z hz
  obtain ⟨x,hx,h₀,e₀⟩ := max_tv hS ⟨z,hz⟩ y hy.2 0
  obtain ⟨u,hu,h₁,e₁⟩ := max_tv hS ⟨z,hz⟩ y hy.2 1
  have hv (w) (hw : w ∈ S) := variation (m := m) (E := E) (R := R) hk w y (hS.nonneg w hw)
    (fun i => (hy.1 i).le) (by rw [map_sub,hS.totals _ hw,ht,sub_self])
  have hp : 0 < P k y := add_pos (mul_pos (hk 5) (hy.1 3)) (mul_pos (hk 8) (hy.1 0))
  have hq : 0 < Q k y := add_pos (mul_pos (hk 5) (hy.1 4)) (mul_pos (hk 8) (hy.1 6))
  have hu' : m * TV (x-y) 0 ≤ P k y * TV (u-y) 1 := by
    linarith only [e₀,(hv x hx).1,mul_le_mul_of_nonneg_left (h₁ x hx) hp.le]
  have hx' : m * TV (u-y) 1 ≤ Q k y * TV (x-y) 0 := by
    linarith only [e₁,(hv u hu).2,mul_le_mul_of_nonneg_left (h₀ u hu) hq.le]
  have ha : TV (x-y) 0 ≤ 0 := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_right hb h,mul_le_mul_of_nonneg_left hu' hm.le,
      mul_le_mul_of_nonneg_left hx' hp.le]
  have hc : TV (u-y) 1 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [hx',mul_nonpos_of_nonneg_of_nonpos hq.le ha]
  have hd := (h₀ z hz).trans ha
  have he := (h₁ z hz).trans hc
  norm_num [TV,envzCons,mag] at hd he
  have hh (i : Fin 8) := abs_nonneg (z i - y i)
  funext i
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  fin_cases i <;> linarith! only [hd,he,hh 0,hh 1,hh 2,hh 3,hh 4,hh 5,hh 6,hh 7]


/-- Effective binding rates accounting for the supply of the free reactants. -/
def sensorCap (k : Fin 11 → ℝ) (m : ℝ) :=
  max (k 5 * k 4 / (m + k 4)) (k 8 * k 1 / (m + k 0 + k 1))

def regulatorCap (k : Fin 11 → ℝ) (m : ℝ) :=
  max (k 5) (k 8 * k 7 / (m + k 7))

theorem equilibrium_totals (hm : 0 < m) (y : State) (hy : Growth.Steady k m E R y) :
    envzCons y = ![E, R] := by
  have h := finite_totals k m E R (fun _ => y) 1 zero_le_one
    (by
      intro s _
      rw [show velocity k m E R y = 0 from funext hy]
      exact hasDerivAt_const _ _)
  funext i
  have he := h i
  have hp : Real.exp (-(m * 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (envzCons y i - ![E, R] i) *
    (1 - Real.exp (-(m * 1))) = 0 by linarith only [he])).resolve_right (sub_pos.mpr hp).ne'

private theorem supply {a b v w u : ℝ} (_ha : 0 < a) (hb : 0 < b)
    (h : b * v ≤ a * (v + w)) (hc : 0 < u) :
    u * v ≤ u * a / b * (v + w) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left h hc.le]

theorem caps (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (y : State) (hy : Growth.PositiveSteady k m E R y) :
    P k y < sensorCap k m * E ∧ Q k y < regulatorCap k m * R := by
  have ht := equilibrium_totals hm y hy.2
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  have ha := hy.2 0
  have hp := hy.2 3
  have hc := hy.2 5
  have hu := hy.2 6
  have hh := hy.2 7
  norm_num [envz_field] at ha hp hc hu hh
  have h₁ := supply (hk 1) (add_pos (add_pos hm (hk 0)) (hk 1))
    (v := y 0) (w := y 1) (by linarith only [ha,hh,mul_pos hm (hy.1 7)]) (hk 8)
  have h₂ := supply (hk 4) (add_pos hm (hk 4)) (v := y 3) (w := y 2)
    (by linarith only [hp,hc,mul_pos hm (hy.1 5),mul_pos (hk 7) (hy.1 5)]) (hk 5)
  have h₃ := supply (hk 7) (add_pos hm (hk 7)) (v := y 6) (w := y 5)
    (by linarith only [hu,hh,mul_pos hm (hy.1 7),mul_pos (hk 10) (hy.1 7)]) (hk 8)
  have hA : 0 < sensorCap k m :=
    lt_max_of_lt_left (div_pos (mul_pos (hk 5) (hk 4)) (add_pos hm (hk 4)))
  have hB : 0 < regulatorCap k m := lt_max_of_lt_left (hk 5)
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_right
    (show _ ≤ sensorCap k m from le_max_right _ _) (add_pos (hy.1 0) (hy.1 1)).le)
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_right
    (show _ ≤ sensorCap k m from le_max_left _ _) (add_pos (hy.1 3) (hy.1 2)).le)
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_right
    (show _ ≤ regulatorCap k m from le_max_right _ _) (add_pos (hy.1 6) (hy.1 5)).le)
  have h₄ := mul_le_mul_of_nonneg_right (show k 5 ≤ regulatorCap k m from le_max_left _ _)
    (hy.1 4).le
  unfold P Q
  constructor
  · linarith only [h₁',h₂',congrArg (fun z => sensorCap k m * z) he,
      mul_pos hA (add_pos (hy.1 5) (hy.1 7))]
  linarith only [h₃',h₄,congrArg (fun z => regulatorCap k m * z) hr,mul_pos hB (hy.1 7)]


/-- Global convergence with uniform attraction on compact sets and stability
in the nonnegative orthant. Only used for strictly positive dilution. -/
def Global (k : Fin 11 → ℝ) (m E R : ℝ) : Prop :=
  ∃ x : State, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E, R] ∧
    (∀ y : ℝ → State, 0 ≤ y 0 →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      Tendsto y atTop (𝓝 x)) ∧
    (∀ A : Set State, IsCompact A → (∀ z ∈ A, 0 ≤ z) →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → State, y 0 ∈ A →
      (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, T ≤ t → dist (y t) x < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → State, 0 ≤ y 0 →
      dist (y 0) x < r → (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
      ∀ t, 0 ≤ t → dist (y t) x < ε)

theorem global_of_attractor (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (x : State) (hx : Growth.PositiveSteady k m E R x) (ha : Attractor k m E R x) :
    Global k m E R := by
  have ht := equilibrium_totals hm x hx.2
  have hs : m = 0 → Growth.Y k < R := fun h => (hm.ne' h).elim
  have hu := uniform hk hm.le hE hR hs x ha
  have hb := stable hk hm.le hE hR hs x ha hx ht
  refine ⟨x,hx,ht,?_,?_,?_⟩
  · intro y hy hd
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have h : admissible m E R (y 0) := ⟨hy,fun e => (hm.ne' e).elim⟩
    obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
    exact ⟨T,hT y rfl hd⟩
  · exact fun A hc hn => hu A hc (fun z hz => ⟨hn z hz,fun e => (hm.ne' e).elim⟩)
  intro ε hε
  obtain ⟨r,hr,h⟩ := hb ε hε
  exact ⟨r,hr,fun y hy => h y hy (fun e => (hm.ne' e).elim)⟩

/-- Explicit growth test with no equilibrium input. -/
theorem cap_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hb : sensorCap k m * E * (regulatorCap k m * R) ≤ m ^ 2) : Global k m E R := by
  obtain ⟨x,hx⟩ := Growth.equilibrium_exists hk hm hE hR
  obtain ⟨ha,hc⟩ := caps hk hm x hx
  have hp : 0 < P k x := add_pos (mul_pos (hk 5) (hx.1 3)) (mul_pos (hk 8) (hx.1 0))
  have hq : 0 < Q k x := add_pos (mul_pos (hk 5) (hx.1 4)) (mul_pos (hk 8) (hx.1 6))
  exact global_of_attractor hk hm hE hR x hx (pool_test hk hm x hx
    (equilibrium_totals hm x hx.2) ((mul_lt_mul ha hc.le hq (hp.trans ha).le).trans_le hb))

/-- Every dilution rate is covered by one interval of regulator totals. -/
theorem scarce_global (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R : ℝ, 0 < R → R ≤ ρ → ∀ m : ℝ, 0 < m → Global k m E R := by
  have hs := Growth.Y_pos hk
  obtain ⟨δ,hδ,hi⟩ := subcritical hk hE (half_pos hs) (half_lt_self hs)
  let K := max (k 5) (k 8)
  have hK : 0 < K := lt_max_of_lt_left (hk 5)
  refine ⟨min (Growth.Y k / 2) (δ ^ 2 / (K ^ 2 * E)),by positivity,?_⟩
  intro R hR hr m hm
  rcases lt_or_ge m δ with h|h
  · obtain ⟨x,ha,ht,hn,hw,hv⟩ := attractor hk hE hR hm.le (fun e => (hm.ne' e).elim)
      (hi m R hm.le h (le_min_iff.mp hr).1)
    exact global_of_attractor hk hm hE hR x (interior hk hE hR hm.le x ht hn hw hv) ha
  have hu : sensorCap k m ≤ K := by
    apply max_le
    · apply le_trans _ (le_max_left _ _)
      rw [div_le_iff₀ (add_pos hm (hk 4))]
      linarith only [mul_pos (hk 5) hm]
    apply le_trans _ (le_max_right _ _)
    rw [div_le_iff₀ (add_pos (add_pos hm (hk 0)) (hk 1))]
    linarith only [mul_pos (hk 8) (add_pos hm (hk 0))]
  have hv : regulatorCap k m ≤ K := by
    apply max_le (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    rw [div_le_iff₀ (add_pos hm (hk 7))]
    linarith only [mul_pos (hk 8) hm]
  have hp : 0 < regulatorCap k m := lt_max_of_lt_left (hk 5)
  apply cap_global hk hm hE hR
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hu hE.le)
    (mul_le_mul_of_nonneg_right hv hR.le) (mul_pos hp hR).le (mul_pos hK hE).le)
  apply le_trans _ (pow_le_pow_left₀ hδ.le h 2)
  linarith only [(le_div_iff₀ (by positivity)).mp (le_min_iff.mp hr).2]

/-- At the paper's unit-rate example the supply test is strict even though
the uncorrected geometric mean exceeds dilution. -/
theorem cap_example :
    sensorCap (fun _ => 1) (1 / 2) * (3 / 5) * (regulatorCap (fun _ => 1) (1 / 2) * (3 / 5)) =
      6 / 25 ∧ (6 / 25 : ℝ) < (1 / 2) ^ 2 ∧ (1 / 2 : ℝ) ^ 2 < (3 / 5) * (3 / 5) ∧
      Global (fun _ => 1) (1 / 2) (3 / 5) (3 / 5) := by
  refine ⟨?_,?_,?_,cap_global (fun _ => zero_lt_one) (by norm_num)
    (by norm_num) (by norm_num) ?_⟩ <;> norm_num [sensorCap,regulatorCap,max_def]

end LeanTheory.CRN.Design.Critical
