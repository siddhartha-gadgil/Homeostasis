/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCriticalGlobal

/-! # Uniform attraction to the depleted region below the critical total -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {E H R m : ℝ} {S : Set State}

/-- The same correction applies to physical states and to test vectors
with the two bulk coordinates frozen. -/
private theorem precursor_bound (hk : ∀ i, 0 < k i) (hH : 0 < H)
    {q l : ℝ} (hq : 0 < q) (hl : 0 < l) :
    ∃ u v C : ℝ, 0 < u ∧ 0 < v ∧ 0 < C ∧
      ∀ b E : ℝ, 0 < E → 1 ≤ E / 2 * l * b →
      ∀ (x : State) (R m : ℝ), (∀ i, 0 ≤ x i) → x 6 ≤ H →
        ((envzCons x = ![E, R] ∧ R ≤ E / 2 * q) ∨ E / 2 ≤ x 3) → 0 ≤ m →
        W k x - C * x 0 - m * F u v l x ≤ F u v l (velocity (Function.update k 5 b) m E R x) := by
  obtain ⟨ha,ht,hb,_⟩ := coeff hk
  have hB := hk 1
  have hD := hk 3
  have hJ := hk 7
  have hK := add_pos (hk 9) (hk 10)
  have hI := hk 6
  have hC := hk 2
  have hA := hk 0
  have hk' := hk 8
  let v := (1 + q + l * (k 6 + k 7)) / k 7 + (τ k + q) / k 3
  let u := (1 + q + v * (k 1 + k 2)) / k 1 + (1 + ratio k + β k + q) / (k 9 + k 10)
  have hv : 0 < v := by unfold v; positivity
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u,v,1 + ratio k + q + u * (k 0 + k 8 * H),hu,hv,by positivity,?_⟩
  intro b E hE h₂ x R m hn hy hx hm
  have hr' : x 4 ≤ q * (x 0 + x 1 + x 2 + x 5 + x 7) + l * b * x 3 * x 4 := by
    have hsum : 0 ≤ x 0 + x 1 + x 2 + x 5 + x 7 := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
    apply le_of_mul_le_mul_left _ (half_pos hE)
    rcases hx with ⟨hx,hr⟩|h
    · have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun hx 0
      have ht : x 4 + x 5 + x 6 + x 7 = R := congrFun hx 1
      have hh := mul_le_mul_of_nonneg_right (show x 4 ≤ E / 2 * q by linarith [hn 5,hn 6,hn 7]) hsum
      linarith only [hh,congrArg (fun z => x 4 * z) he,mul_nonneg hE.le (hn 4),
        mul_le_mul_of_nonneg_right h₂ (mul_nonneg (hn 3) (hn 4))]
    linarith only [mul_le_mul_of_nonneg_right h (hn 4),
      mul_nonneg (mul_pos (half_pos hE) hq).le hsum,
      mul_le_mul_of_nonneg_right h₂ (mul_nonneg (hn 3) (hn 4))]
  have hj : 1 + q + l * (k 6 + k 7) ≤ v * k 7 := by
    rw [← div_le_iff₀ hJ]; unfold v; exact le_add_of_nonneg_right (by positivity)
  have hd : τ k + q ≤ v * k 3 := by
    rw [← div_le_iff₀ hD]; unfold v; exact le_add_of_nonneg_left (by positivity)
  have hz : 1 + q + v * (k 1 + k 2) ≤ u * k 1 := by
    rw [← div_le_iff₀ hB]; unfold u; exact le_add_of_nonneg_right (by positivity)
  have hh : 1 + ratio k + β k + q ≤ u * (k 9 + k 10) := by
    rw [← div_le_iff₀ hK]; unfold u; exact le_add_of_nonneg_left (by positivity)
  have hs := mul_le_mul_of_nonneg_left hy
    (mul_nonneg (mul_nonneg hu.le hk'.le) (hn 0))
  norm_num [F,velocity,envz_field,W,Function.update_apply]
  linarith only [hr',hs,mul_nonneg (mul_nonneg hv.le hA.le) (hn 0),
    mul_le_mul_of_nonneg_right hj (hn 5),
    mul_le_mul_of_nonneg_right hd (hn 2),mul_le_mul_of_nonneg_right hz (hn 1),
    mul_le_mul_of_nonneg_right hh (hn 7),mul_nonneg (mul_nonneg hv.le hm) hE.le]

/-- Positive weights for both the absolute displacement and the actual state. -/
structure Gauge (k : Fin 11 → ℝ) (E H : ℝ) where
  L : State →L[ℝ] ℝ
  rate : ℝ
  pos : 0 < rate
  bounds : ∀ x : State, (∀ i, 0 ≤ x i) → W k x / 2 ≤ L x ∧ L x ≤ W k x
  decay : ∀ (x : State) (R m : ℝ), (∀ i, 0 ≤ x i) → x 6 ≤ H →
    ((envzCons x = ![E, R] ∧ R ≤ H) ∨ E / 2 ≤ x 3) → 0 ≤ m →
    L (velocity k m E R x) ≤ m * (E + R) - rate * W k x

/-- One decay rate for every transfer association and sensor abundance with
bounded regulator/sensor ratio and a common lower bound on association times sensor. -/
theorem uniform_gauge (hk : ∀ i, 0 < k i) (hH : 0 < H) (hs : H < Growth.Y k)
    {q l : ℝ} (hq : 0 < q) (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ ∀ b E U : ℝ, 0 < E → 1 ≤ E / 2 * l * b → U ≤ H → U ≤ E / 2 * q →
      ∃ p : Gauge (Function.update k 5 b) E U, p.rate = r := by
  obtain ⟨u,v,C,hu,hv,hC,hF⟩ := precursor_bound hk hH hq hl
  have hd := (coeff hk).2.2.2
  let ε := min ((1 / 2) / (u + v + l)) (k 8 * β k * (Growth.Y k - H) / C)
  have he : 0 < ε := lt_min (by positivity) (div_pos (mul_pos hd (sub_pos.mpr hs)) hC)
  let L : State →ₗ[ℝ] ℝ :=
    { toFun := fun x => W k x - ε * F u v l x
      map_add' := by intro x y; simp [W,F]; ring
      map_smul' := by intro a x; simp [W,F]; ring }
  have hb (x : State) (hn : ∀ i, 0 ≤ x i) : W k x / 2 ≤ L x ∧ L x ≤ W k x := by
    obtain ⟨hw,hx⟩ := lower hk x hn
    have hw' : x 0 + x 1 + x 5 ≤ W k x := by
      linarith only [hx,hn 4,hn 7,mul_nonneg (coeff hk).2.1.le (hn 2)]
    have hf : F u v l x ≤ (u + v + l) * W k x := by
      unfold F
      linarith only [mul_le_mul_of_nonneg_left (show x 0 ≤ W k x by linarith [hn 1,hn 5]) hu.le,
        mul_le_mul_of_nonneg_left (show x 1 ≤ W k x by linarith [hn 0,hn 5]) hv.le,
        mul_le_mul_of_nonneg_left (show x 5 ≤ W k x by linarith [hn 0,hn 1]) hl.le]
    have he' : ε * (u + v + l) ≤ 1 / 2 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    have hf' : 0 ≤ F u v l x := add_nonneg
      (add_nonneg (mul_nonneg hu.le (hn 0)) (mul_nonneg hv.le (hn 1))) (mul_nonneg hl.le (hn 5))
    change W k x / 2 ≤ W k x - ε * F u v l x ∧ W k x - ε * F u v l x ≤ W k x
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hf he.le,mul_nonneg he.le hf',
      mul_le_mul_of_nonneg_right he' hw]
  refine ⟨ε,he,?_⟩
  intro b E U hE hbind hU hq'
  refine ⟨⟨L.toContinuousLinearMap,ε,he,hb,?_⟩,rfl⟩
  intro x R m hn hy hx hm
  have hx' : (envzCons x = ![E, R] ∧ R ≤ E / 2 * q) ∨ E / 2 ≤ x 3 :=
    hx.imp_left (fun h => ⟨h.1,h.2.trans hq'⟩)
  have hy' := hy.trans hU
  let j := Function.update k 5 b
  have hd' : W k (velocity j m E R x) =
      k 8 * β k * x 0 * (x 6 - Growth.Y k) + m * (E + R - W k x) := by
    have hpos : 0 < b := pos_of_mul_pos_right (zero_lt_one.trans_le hbind)
      (mul_pos (half_pos hE) hl).le
    have hj : ∀ i, 0 < j i := by
      intro i
      by_cases hi : i = 5
      · simpa [j,hi] using hpos
      simpa [j,hi] using hk i
    exact drift hj x
  have h₁ : ε * C ≤ k 8 * β k * (Growth.Y k - H) := (le_div_iff₀ hC).mp (min_le_right _ _)
  have h₂ : 0 ≤ W k x - ε * F u v l x :=
    (div_nonneg (lower hk _ hn).1 zero_le_two).trans (hb x hn).1
  change W k (velocity j m E R x) - ε * F u v l (velocity j m E R x) ≤ m * (E + R) - ε * W k x
  rw [hd']
  linarith only [mul_le_mul_of_nonneg_left (hF b E hE hbind x R m hn hy' hx' hm) he.le,
    mul_le_mul_of_nonneg_right h₁ (hn 0),mul_nonneg hm h₂,
    mul_le_mul_of_nonneg_left hy' (mul_nonneg hd.le (hn 0))]

theorem gauge (hk : ∀ i, 0 < k i) (hE : 0 < E) (hH : 0 < H) (hs : H < Growth.Y k) :
    Nonempty (Gauge k E H) := by
  have hb := hk 5
  obtain ⟨_,_,h⟩ := uniform_gauge hk hH hs (div_pos hH (half_pos hE))
    (div_pos zero_lt_one (mul_pos hb (half_pos hE)))
  obtain ⟨p,_⟩ := h (k 5) E H hE (by field_simp; exact le_rfl) le_rfl
    (mul_div_cancel₀ _ (half_pos hE).ne').ge
  rw [Function.update_eq_self] at p
  exact ⟨p⟩

variable (p : Gauge k E H)

theorem Gauge.trap (hm : 0 ≤ m) (hR : R ≤ H)
    (hS : Core k m E R S) (x : State) (hx : x ∈ S) :
    p.rate * W k x ≤ 2 * m * (E + H) := by
  obtain ⟨z,hz,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ p.L.continuous.continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have he : IsLocalMax (fun t => p.L (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp
    rw [hg]
    exact hmax (hcl t)
  have hd := he.hasDerivAt_eq_zero (p.L.hasFDerivAt.comp_hasDerivAt 0 (dg 0))
  rw [hg] at hd
  have ht : z 4 + z 5 + z 6 + z 7 = R := congrFun (hS.totals _ hz) 1
  have hn := hS.nonneg z hz
  have h := p.decay z R m hn (by linarith [hn 4,hn 5,hn 7]) (Or.inl ⟨hS.totals _ hz,hR⟩) hm
  have hx' : W k x / 2 ≤ W k z := (p.bounds x (hS.nonneg _ hx)).1.trans
    (le_trans (show p.L x ≤ p.L z from hmax hx) (p.bounds z hn).2)
  linarith only [hd,h,mul_le_mul_of_nonneg_left hx' p.pos.le,mul_le_mul_of_nonneg_left hR hm]


/-- Absolute values in the eight species, component by component. -/
def mag (x : State) : State := fun i => |x i|

theorem Gauge.mono {x y : State} (h : ∀ i, i ≠ 3 → i ≠ 6 → x i ≤ y i) : p.L x ≤ p.L y := by
  let z : State := fun i => if i = 3 ∨ i = 6 then |y i - x i| else 0
  have hz : ∀ i, 0 ≤ z i := by intro i; unfold z; split <;> simp
  have he : p.L z ≤ 0 := (p.bounds z hz).2.trans (by simp [W,z])
  have hn (i) : 0 ≤ (y - x + z) i := by
    simp only [Pi.add_apply,Pi.sub_apply,z]
    split
    · linarith [neg_le_abs (y i - x i)]
    · rename_i hi
      exact add_nonneg (sub_nonneg.mpr (h i (fun h => hi (.inl h)) (fun h => hi (.inr h)))) le_rfl
  have hp : 0 ≤ p.L (y - x + z) := by
    have h' : p.L (0 : State) ≤ p.L (y - x + z) := by
      rw [map_zero]
      apply le_trans _ (p.bounds _ hn).1
      have hW := (p.bounds _ hn)
      linarith only [hW.1,hW.2]
    simpa using h'
  rw [map_add,map_sub] at hp
  linarith

theorem Gauge.congr {x y : State} (h : ∀ i, i ≠ 3 → i ≠ 6 → x i = y i) : p.L x = p.L y :=
  le_antisymm (p.mono fun i hi hj => (h i hi hj).le) (p.mono fun i hi hj => (h i hi hj).ge)

theorem size (hk : ∀ i, 0 < k i) (d : State) (ht : envzCons d = 0) :
    |d 3| ≤ (1 + 1 / τ k) * W k (mag d) ∧ |d 6| ≤ W k (mag d) := by
  have he : d 0 + d 1 + d 2 + d 3 + d 5 + d 7 = 0 := congrFun ht 0
  have hr : d 4 + d 5 + d 6 + d 7 = 0 := congrFun ht 1
  have hp := (coeff hk).2.1
  have h := (lower hk (mag d) (fun i => abs_nonneg _)).2
  change |d 0| + |d 1| + τ k * |d 2| + |d 4| + |d 5| + |d 7| ≤ W k (mag d) at h
  have h₂ : |d 2| ≤ W k (mag d) / τ k := by
    rw [le_div_iff₀ hp]
    linarith only [h,abs_nonneg (d 0),abs_nonneg (d 1),abs_nonneg (d 4),
      abs_nonneg (d 5),abs_nonneg (d 7)]
  rw [add_mul,one_mul,one_div,inv_mul_eq_div,abs_le,abs_le]
  constructor <;> constructor <;> linarith only [he,hr,h,h₂,mul_nonneg hp.le (abs_nonneg (d 2)),
    le_abs_self (d 0),le_abs_self (d 1),le_abs_self (d 2),le_abs_self (d 4),le_abs_self (d 5),
    le_abs_self (d 7),neg_le_abs (d 0),neg_le_abs (d 1),neg_le_abs (d 2),neg_le_abs (d 4),
    neg_le_abs (d 5),neg_le_abs (d 7)]

theorem mag_pos (hk : ∀ i, 0 < k i) (d : State) (ht : envzCons d = 0) (hn : d ≠ 0) :
    0 < W k (mag d) := by
  obtain ⟨hw,h⟩ := lower hk (mag d) (fun i => abs_nonneg _)
  refine lt_of_le_of_ne hw ?_
  intro hz
  obtain ⟨h₃,h₆⟩ := size hk d ht
  rw [← hz,mul_zero] at h₃
  rw [← hz] at h₆
  have hp := (coeff hk).2.1
  have h₂ : mag d 2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hp
    have ha (i) : 0 ≤ mag d i := abs_nonneg _
    linarith only [hz,h,ha 0,ha 1,ha 4,ha 5,ha 7]
  have ha (i) : 0 ≤ mag d i := abs_nonneg _
  apply hn
  funext i
  apply abs_nonpos_iff.mp
  change mag d i ≤ 0
  change mag d 3 ≤ 0 at h₃
  change mag d 6 ≤ 0 at h₆
  fin_cases i <;> simp <;> linarith only [h,hz,h₂,h₃,h₆,ha 0,ha 1,ha 4,ha 5,ha 7,
    mul_nonneg hp.le (ha 2)]


/-- A supporting functional of the componentwise absolute value at d. -/
def touch (d e : State) : State := fun i => if d i < 0 then -e i else e i

theorem touch_le (d e : State) (i : Fin 8) : touch d e i ≤ mag e i := by
  unfold touch mag
  split
  · exact neg_le_abs _
  · exact le_abs_self _

theorem touch_self (d : State) : touch d d = mag d := by
  funext i
  unfold touch mag
  split
  · exact (abs_of_neg (by assumption)).symm
  · exact (abs_of_nonneg (le_of_not_gt (by assumption))).symm

/-- Freeze the two bulk concentrations at x while measuring all other
components by their absolute displacement. -/
def testState (x d : State) : State :=
  ![|d 0|,|d 1|,|d 2|,x 3,|d 4|,|d 5|,x 6,|d 7|]

def leakage (k : Fin 11 → ℝ) (y d : State) : State :=
  let a := k 8 * y 0 * |d 6|
  let b := k 5 * y 4 * |d 3|
  ![a,0,0,0,b,b,0,a]

theorem majorize (hk : ∀ i, 0 < k i) (x y d : State)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (i : Fin 8) (hi : i ≠ 3) (hj : i ≠ 6) :
    touch d (secantField k x y d) i ≤
      (velocity k 0 E R (testState x d) + leakage k y d) i := by
  have h (a : ℝ) (ha : 0 < a) (j : Fin 8) :=
    And.intro (mul_le_mul_of_nonneg_left (le_abs_self (d j)) ha.le)
      (mul_le_mul_of_nonneg_left (neg_le_abs (d j)) ha.le)
  have h' (a : ℝ) (ha : 0 ≤ a) (j : Fin 8) :=
    And.intro (mul_le_mul_of_nonneg_left (le_abs_self (d j)) ha)
      (mul_le_mul_of_nonneg_left (neg_le_abs (d j)) ha)
  have h₃ := h' _ (mul_nonneg (hk 5).le (hy 4)) 3
  have h₆ := h' _ (mul_nonneg (hk 8).le (hy 0)) 6
  have h₀ := h' _ (mul_nonneg (hk 8).le (hx 6)) 0
  have h₄ := h' _ (mul_nonneg (hk 5).le (hx 3)) 4
  fin_cases i
  all_goals first | contradiction |
    norm_num [touch,secantField,velocity,envz_field,testState,leakage]
  all_goals
    split
    · rename_i hh
      rw [abs_of_neg hh]
      linarith only [h₃.1,h₃.2,h₆.1,h₆.2,h₀.2,h₄.2,(h _ (hk 1) 1).2,
        (h _ (hk 9) 7).2,(h _ (hk 10) 7).2,(h _ (hk 0) 0).2,(h _ (hk 3) 2).2,
        (h _ (hk 7) 5).2,(h _ (hk 2) 1).2,(h _ (hk 6) 5).2]
    · rename_i hh
      rw [abs_of_nonneg (le_of_not_gt hh)]
      linarith only [h₃.1,h₃.2,h₆.1,h₆.2,h₀.1,h₄.1,(h _ (hk 1) 1).1,
        (h _ (hk 9) 7).1,(h _ (hk 10) 7).1,(h _ (hk 0) 0).1,(h _ (hk 3) 2).1,
        (h _ (hk 7) 5).1,(h _ (hk 2) 1).1,(h _ (hk 6) 5).1]


/-- Cost of the two cross terms from the product rule. -/
def cost (k : Fin 11 → ℝ) :=
  (2 + 2 * ratio k + β k) * k 8 + 2 * k 5 * (1 + 1 / τ k)

theorem leakage_bound (hk : ∀ i, 0 < k i) (y d : State) (hy : ∀ i, 0 ≤ y i)
    (ht : envzCons d = 0) :
    p.L (leakage k y d) ≤ cost k * W k y * W k (mag d) := by
  obtain ⟨ha,hτ,hβ,_⟩ := coeff hk
  have h₅ := hk 5
  have h₈ := hk 8
  have hy₀ := hy 0
  have hy₄ := hy 4
  have hn (i) : 0 ≤ leakage k y d i := by
    fin_cases i <;> norm_num [leakage] <;> positivity
  apply (p.bounds _ hn).2.trans
  obtain ⟨hw,h⟩ := lower hk y hy
  have h₀ : y 0 ≤ W k y := by
    linarith only [h,hy 1,hy 4,hy 5,hy 7,mul_nonneg hτ.le (hy 2)]
  have h₄ : y 4 ≤ W k y := by
    linarith only [h,hy 0,hy 1,hy 5,hy 7,mul_nonneg hτ.le (hy 2)]
  obtain ⟨h₃,h₆⟩ := size hk d ht
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul h₀ h₆ (abs_nonneg _) hw)
    (show 0 ≤ (2 + 2 * ratio k + β k) * k 8 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul h₄ h₃ (abs_nonneg _) hw) h₅.le
  unfold cost
  change W k (leakage k y d) ≤ _
  conv_lhs => norm_num [W,leakage]
  linarith only [h₁,h₂]

theorem Gauge.strict (hk : ∀ i, 0 < k i) (hR : R ≤ H) (x y d : State)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (ht : envzCons x = ![E, R])
    (hd : envzCons d = 0) (hne : d ≠ 0) (h₃ : E / 2 ≤ x 3) (hc : cost k * W k y < p.rate) :
    p.L (touch d (secantField k x y d)) < 0 := by
  have h := p.mono (majorize (E := E) (R := R) hk x y d hx hy)
  rw [map_add] at h
  have hn (i) : 0 ≤ testState x d i := by
    fin_cases i <;> simp [testState,abs_nonneg,hx]
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun ht 1
  have hh : testState x d 6 ≤ H := show x 6 ≤ H by linarith [hx 4,hx 5,hx 7]
  have hv := p.decay (testState x d) R 0 hn hh (Or.inr h₃) le_rfl
  have hw : W k (testState x d) = W k (mag d) := by simp [W,testState,mag]
  rw [hw,zero_mul] at hv
  linarith only [h,hv,leakage_bound p hk y d hy hd,mul_lt_mul_of_pos_right hc (mag_pos hk d hd hne)]

theorem Gauge.single (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hR : R ≤ H)
    (hS : Core k m E R S) (h₃ : ∀ x ∈ S, E / 2 ≤ x 3)
    (hc : ∀ x ∈ S, cost k * W k x < p.rate) : S.Subsingleton := by
  intro u hu v hv
  by_contra hne
  let f := fun z : State × State => p.L (mag (z.1 - z.2))
  have hf : Continuous f := by unfold f mag; fun_prop
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmax⟩ := (hS.compact.prod hS.compact).exists_isMaxOn
    ⟨(u,v),hu,hv⟩ hf.continuousOn
  have ht (a b : State) (ha : a ∈ S) (hb : b ∈ S) : envzCons (a-b) = 0 := by
    rw [map_sub,hS.totals _ ha,hS.totals _ hb,sub_self]
  have hp : 0 < p.L (mag (x-y)) :=
    (half_pos (mag_pos hk _ (ht u v hu hv) (sub_ne_zero.mpr hne))).trans_le
      ((p.bounds (mag (u-v)) (fun _ => abs_nonneg _)).1.trans (hmax (a := (u,v)) ⟨hu,hv⟩))
  have hn : x-y ≠ 0 := by
    intro h
    rw [h,show mag 0 = 0 by ext; simp [mag],map_zero] at hp
    exact lt_irrefl _ hp
  have hlt := p.strict hk hR x y _ (hS.nonneg x hx) (hS.nonneg y hy) (hS.totals x hx)
    (ht x y hx hy) hn (h₃ x hx) (hc y hy)
  obtain ⟨g,hg,hg',dg⟩ := hS.lift x hx
  obtain ⟨l,hl,hl',dl⟩ := hS.lift y hy
  have he : IsLocalMax (fun t => p.L (touch (x-y) (g t - l t))) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg,hl,touch_self]
    apply le_trans _ (show p.L (mag (g t-l t)) ≤ p.L (mag (x-y)) from
      hmax (a := (g t,l t)) ⟨hg' t,hl' t⟩)
    exact p.mono fun i _ _ => touch_le _ _ i
  have hd : HasDerivAt (fun t => touch (x-y) (g t - l t))
      (touch (x-y) (velocity k m E R x - velocity k m E R y)) 0 := by
    have h := (dg 0).sub (dl 0)
    rw [hg,hl] at h
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hh : x i - y i < 0
    · simpa only [touch,hh,↓reduceIte,Pi.sub_apply] using! (hasDerivAt_pi.mp h i).neg
    · simpa only [touch,hh,↓reduceIte,Pi.sub_apply] using hasDerivAt_pi.mp h i
  have hz := he.hasDerivAt_eq_zero (p.L.hasFDerivAt.comp_hasDerivAt 0 hd)
  have hs (d e : State) : touch d (e - m • d) = touch d e - m • mag d := by
    rw [← touch_self d]
    funext i
    simp only [touch,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [secant_eq,hs,map_sub,map_smul,smul_eq_mul] at hz
  linarith only [hz,hlt,mul_nonneg hm hp.le]


/-- Explicit sufficient inequalities given the linear weights. -/
theorem Gauge.isolate (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hR : R ≤ H)
    (h₁ : (1 + 1 / τ k) * (2 * m * (E + H)) ≤ p.rate * (E / 2))
    (h₂ : cost k * (2 * m * (E + H)) < p.rate ^ 2) : Isolated k m E R := by
  intro S hS _
  have ht := (coeff hk).2.1
  apply p.single hk hm hR hS
  · intro x hx
    have h := corner_distance hk x (hS.nonneg _ hx) (hS.totals _ hx)
    rw [dist_eq_norm] at h
    have hl := (norm_le_pi_norm (x - corner E R) 3).trans h
    norm_num [corner,Real.norm_eq_abs] at hl
    rw [← one_div] at hl
    apply le_of_mul_le_mul_left _ p.pos
    linarith only [h₁,mul_le_mul_of_nonneg_left (abs_le.mp hl).1 p.pos.le,
      mul_le_mul_of_nonneg_left (p.trap hm hR hS x hx) (show 0 ≤ 1 + 1 / τ k by positivity)]
  intro x hx
  have hc : 0 ≤ cost k := by
    obtain ⟨ha,_,hb,_⟩ := coeff hk
    have h₅ := hk 5
    have h₈ := hk 8
    unfold cost
    positivity
  apply lt_of_mul_lt_mul_left _ p.pos.le
  linarith only [h₂,mul_le_mul_of_nonneg_left (p.trap hm hR hS x hx) hc]

/-- Uniformity down to arbitrarily small regulator totals. -/
theorem subcritical (hk : ∀ i, 0 < k i) (hE : 0 < E) (hH : 0 < H) (hs : H < Growth.Y k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m R : ℝ, 0 ≤ m → m < δ → R ≤ H → Isolated k m E R := by
  obtain ⟨p⟩ := gauge hk hE hH hs
  have hp := p.pos
  have h : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (1 + 1 / τ k) * (2 * t * (E + H)) < p.rate * (E / 2) ∧
      cost k * (2 * t * (E + H)) < p.rate ^ 2 := by
    apply Filter.Eventually.and
    · exact (show Continuous (fun t => (1 + 1 / τ k) * (2 * t * (E + H))) by fun_prop).continuousAt
        |>.eventually (gt_mem_nhds (by simp only [mul_zero,zero_mul]; positivity))
    exact (show Continuous (fun t => cost k * (2 * t * (E + H))) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by simp only [mul_zero,zero_mul]; positivity))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  intro m R hm hm' hR
  have hh := hd (y := m) (by simpa [Real.dist_eq,abs_of_nonneg hm] using hm')
  exact p.isolate hk hm hR hh.1.le hh.2

theorem extended_isolation (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m R : ℝ, 0 ≤ m → m < δ → 0 < R → R < Growth.Y k + δ →
      Isolated k m E R := by
  obtain ⟨ε,hε,h⟩ := isolation hk hE
  have hs := Growth.Y_pos hk
  let H := max (Growth.Y k / 2) (Growth.Y k - ε)
  have hH : 0 < H := lt_max_of_lt_left (half_pos hs)
  have hu : H < Growth.Y k := max_lt (half_lt_self hs) (sub_lt_self _ hε)
  obtain ⟨δ,hδ,hl⟩ := subcritical hk hE hH hu
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro m R hm hm' hR hr
  rcases le_or_gt R H with hb|hb
  · exact hl m R hm (lt_min_iff.mp hm').2 hb
  have hb' : Growth.Y k - ε < R := (le_max_right _ _).trans_lt hb
  exact h m R hm (lt_min_iff.mp hm').1 hR (abs_lt.mpr (by
    constructor <;> linarith [min_le_left ε δ]))


/-- Global asymptotic stability up to and slightly beyond the critical total,
uniform in the choice of the positive regulator total for the dilution cutoff. -/
theorem extended_global (hk : ∀ i, 0 < k i) (hE : 0 < E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m R : ℝ, 0 ≤ m → m < δ → 0 < R → R < Growth.Y k + δ →
      (m = 0 → Growth.Y k < R) →
      ∃ x : State, Growth.PositiveSteady k m E R x ∧ envzCons x = ![E, R] ∧
      (∀ y : ℝ → State, admissible m E R (y 0) →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        Tendsto y atTop (𝓝 x)) ∧
      (∀ A : Set State, IsCompact A → (∀ z ∈ A, admissible m E R z) →
        ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ y : ℝ → State, y 0 ∈ A →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, T ≤ t → dist (y t) x < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ y : ℝ → State, 0 ≤ y 0 →
        (m = 0 → envzCons (y 0) = ![E, R]) → dist (y 0) x < r →
        (∀ t, 0 ≤ t → HasDerivAt y (velocity k m E R (y t)) t) →
        ∀ t, 0 ≤ t → dist (y t) x < ε) := by
  obtain ⟨δ,hδ,hi⟩ := extended_isolation hk hE
  refine ⟨δ,hδ,?_⟩
  intro m R hm hm' hR hr hs
  obtain ⟨x,hat,ht,hn,hw,hv⟩ := attractor hk hE hR hm hs (hi m R hm hm' hR hr)
  have hx := interior hk hE hR hm x ht hn hw hv
  have hu := uniform hk hm hE hR hs x hat
  refine ⟨x,hx,ht,?_,hu,stable hk hm hE hR hs x hat hx ht⟩
  intro y hy hd
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨T,_,hT⟩ := hu {y 0} isCompact_singleton (by simpa) ε hε
  exact ⟨T,hT y rfl hd⟩

end LeanTheory.CRN.Design.Critical
