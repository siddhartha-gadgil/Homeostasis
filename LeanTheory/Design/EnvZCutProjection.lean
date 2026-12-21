/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCuts

/-! # Projection of complete EnvZ trajectories to total phosphorylated OmpR -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Cut

open Phase Sensor Filter Set
open scoped Topology

variable {k : Fin 11 → ℝ} {m E R Y q c : ℝ} {S : Set State}

def gap (q c : ℝ) (s : Cut) (d : State) :=
  (mass s d / weight q s) ^ 2 - (c * total d) ^ 2

theorem gap_deriv (q c : ℝ) (s : Cut) {g : ℝ → State} {v : State} {t : ℝ}
    (h : HasDerivAt g v t) :
    HasDerivAt (fun z => gap q c s (g z))
      (2 * (mass s (g t) / weight q s) * (mass s v / weight q s) -
        2 * (c * total (g t)) * (c * total v)) t := by
  simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat] using!
    (((mass_deriv s h).div_const (weight q s)).pow 2).sub (((total_deriv h).const_mul c).pow 2)

private theorem incompatible {U w z a b D P G : ℝ}
    (hm : 0 ≤ m) (hc : 0 < c) (hw : 0 < w) (hw' : w ≤ 2) (hu : 0 < U)
    (hp : 0 ≤ P) (hD : 0 ≤ D) (hgap : (c * z) ^ 2 < U ^ 2)
    (ha : a + m * (U * w) ≤ -(G * U) + P * (|z| + 2 * U))
    (hb : |b + m * z| ≤ 2 * D * U)
    (hstat : 2 * U * (a / w) - 2 * (c * z) * (c * b) = 0)
    (htest : P * (2 + 1 / c) + 4 * c * D < G) : False := by
  have hz : |c*z| < U := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hu.le,sq_abs]
    exact hgap
  have hz' : |z| ≤ U / c := by
    rw [le_div_iff₀ hc,mul_comm]
    rw [abs_mul,abs_of_pos hc] at hz
    exact hz.le
  have h₁ : a + m * (U*w) < -(4*c*D*U) := by
    rw [div_eq_mul_inv] at htest hz'
    linarith only [ha,mul_le_mul_of_nonneg_left hz' hp,mul_lt_mul_of_pos_right htest hu]
  have h₂ : a / w + m * U < -(2*c*D*U) := by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ hw]
    linarith only [h₁,mul_le_mul_of_nonneg_right hw' (mul_nonneg (mul_nonneg hc.le hD) hu.le)]
  have h₃ : -(U * (c * (2 * D * U))) ≤ c*z * (c * (b + m*z)) := by
    apply (abs_le.mp (show |c*z * (c * (b + m*z))| ≤ U * (c * (2 * D * U)) from ?_)).1
    rw [abs_mul,abs_mul c (b + m*z),abs_of_pos hc]
    exact mul_le_mul hz.le (mul_le_mul_of_nonneg_left hb hc.le) (by positivity) hu.le
  linarith only [hstat,h₃,mul_lt_mul_of_pos_left h₂ hu,mul_le_mul_of_nonneg_left hgap.le hm]

private theorem maximum (hc : IsCompact S) (hne : S.Nonempty) (q c : ℝ) :
    ∃ s : Cut, ∃ x ∈ S, ∃ y ∈ S, ∀ t : Cut, ∀ u ∈ S, ∀ v ∈ S,
      gap q c t (u-v) ≤ gap q c s (x-y) := by
  have aux (t : Cut) := (hc.prod hc).exists_isMaxOn (hne.prod hne)
    (f := fun z : State × State => gap q c t (z.1 - z.2))
    (show Continuous (fun z : State × State => gap q c t (z.1 - z.2)) by
      unfold gap mass total; fun_prop).continuousOn
  choose z hz hmax using aux
  obtain ⟨s,hs⟩ := Finite.exists_max (fun t => gap q c t ((z t).1 - (z t).2))
  exact ⟨s,_,(hz s).1,_,(hz s).2,fun t u hu v hv =>
    le_trans (hmax t (a := (u,v)) ⟨hu,hv⟩) (hs t)⟩


/-- Quantitative sufficient condition, only on the set under investigation. -/
def margin (k : Fin 11 → ℝ) (q c : ℝ) (y : State) :=
  P k y * (2 + 1 / c) + 4 * c * (k 7 + k 10) < q ^ 5

private theorem nonpositive (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (b : Budget k Y q)
    (hc : 0 < c) (hS : Core k m E R S)
    (hy : ∀ x ∈ S, x 6 ≤ Y) (hmargin : ∀ x ∈ S, margin k q c x)
    (s : Cut) (x y : State) (hx : x ∈ S) (hz : y ∈ S)
    (hmax : ∀ t : Cut, ∀ u ∈ S, ∀ v ∈ S, gap q c t (u-v) ≤ gap q c s (x-y))
    (hsgn : 0 ≤ mass s (x-y)) : gap q c s (x-y) ≤ 0 := by
  by_contra! h
  let d := x-y
  let U := mass s d / weight q s
  have hw (t : Cut) := zero_lt_one.trans_le (weights b.pos b.small t).1
  have hgap : (c * total d)^2 < U^2 := sub_pos.mp h
  have hu : 0 < U := by
    refine lt_of_le_of_ne (div_nonneg hsgn (hw s).le) ?_
    intro he
    rw [← he] at hgap
    linarith [sq_nonneg (c * total d)]
  have ht : envzCons d = 0 := by
    unfold d
    rw [map_sub,hS.totals _ hx,hS.totals _ hz,sub_self]
  have ha : Active q U s d := by
    refine ⟨hu,(div_mul_cancel₀ _ (hw s).ne').symm,?_⟩
    intro t
    have hn := hmax t x hx y hz
    unfold gap at hn
    rw [sub_le_sub_iff_right] at hn
    have hh := (sq_le_sq.mp hn).trans (abs_of_pos hu).le
    rw [abs_div,abs_of_pos (hw t),div_le_iff₀ (hw t)] at hh
    exact hh
  obtain ⟨g,hg,hg',dg⟩ := hS.lift x hx
  obtain ⟨l,hl,hl',dl⟩ := hS.lift y hz
  have hloc : IsLocalMax (fun t => gap q c s (g t - l t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg,hl]
    exact hmax s _ (hg' t) _ (hl' t)
  have he := hloc.hasDerivAt_eq_zero (gap_deriv q c s ((dg 0).sub (dl 0)))
  rw [hg,hl] at he
  obtain ⟨h₁,h₂⟩ := displacement (m := m) (E := E) (R := R) hk b x y (hS.nonneg x hx)
    (hS.nonneg y hz) (hy x hx) ht ha
  rw [ha.hit] at h₁
  have hp : 0 ≤ P k y := add_nonneg (mul_nonneg (hk 5).le (hS.nonneg y hz 3))
    (mul_nonneg (hk 8).le (hS.nonneg y hz 0))
  exact incompatible hm hc (hw s) (weights b.pos b.small s).2 hu hp
    (add_pos (hk 7) (hk 10)).le hgap h₁ h₂ he (hmargin y hz)

/-- On every compact set swept by complete orbits satisfying the test,
the total phosphorylated pool determines every sensor concentration. -/
theorem projection (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (b : Budget k Y q)
    (hc : 0 < c) (hS : Core k m E R S)
    (hy : ∀ x ∈ S, x 6 ≤ Y) (hmargin : ∀ x ∈ S, margin k q c x)
    (x y : State) (hx : x ∈ S) (hz : y ∈ S)
    (i : Fin 8) (hi : i ≠ 4) (hj : i ≠ 6) :
    |x i - y i| ≤ 2 * c * |total x - total y| := by
  obtain ⟨s,u,hu,v,hv,hmax⟩ := maximum hS.compact ⟨x,hx⟩ q c
  have h : gap q c s (u-v) ≤ 0 := by
    rcases le_total 0 (mass s (u-v)) with hp|hp
    · exact nonpositive hk hm b hc hS hy hmargin s u v hu hv hmax hp
    have he : gap q c s (u-v) = gap q c s (v-u) := by
      simp only [gap,mass_sub,total_sub]
      ring
    rw [he]
    apply nonpositive hk hm b hc hS hy hmargin s v u hv hu
    · exact fun t w hw z hz => (hmax t w hw z hz).trans_eq he
    rw [mass_sub] at hp ⊢
    linarith
  obtain ⟨t,ht⟩ := point (x-y) i hi hj
  have hh := sub_nonpos.mp ((hmax t x hx y hz).trans h)
  have hw := zero_lt_one.trans_le (weights b.pos b.small t).1
  have h' := sq_le_sq.mp hh
  rw [abs_div,abs_of_pos hw,ht,Pi.sub_apply,total_sub,abs_mul,abs_of_pos hc,
    div_le_iff₀ hw] at h'
  linarith only [h',mul_le_mul_of_nonneg_left (weights b.pos b.small t).2
    (mul_nonneg hc.le (abs_nonneg (total x - total y)))]


private theorem flat {f g : ℝ → ℝ} {a b L : ℝ}
    (ha : HasDerivAt f a 0) (hb : HasDerivAt g b 0)
    (hl : ∀ t, |f t - f 0| ≤ L * |g t - g 0|) (hz : b = 0) : a = 0 := by
  have h : |a| ≤ L * |b| := by
    apply le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.mp ha).abs
      ((hasDerivAt_iff_tendsto_slope_zero.mp hb).abs.const_mul L)
    filter_upwards with t
    simp only [smul_eq_mul,abs_mul]
    linarith only [mul_le_mul_of_nonneg_left (hl (0+t)) (abs_nonneg t⁻¹)]
  rw [hz,abs_zero,mul_zero] at h
  exact abs_nonpos_iff.mp h

/-- A turning point in the scalar projection on a complete trajectory
is necessarily stationary. -/
theorem turning (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (b : Budget k Y q)
    (hc : 0 < c) (hS : Core k m E R S)
    (hy : ∀ x ∈ S, x 6 ≤ Y) (hmargin : ∀ x ∈ S, margin k q c x)
    (x : State) (hx : x ∈ S) (hext : IsMinOn total S x ∨ IsMaxOn total S x) :
    velocity k m E R x = 0 := by
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift x hx
  have hd := dg 0
  rw [hg] at hd
  have ht : total (velocity k m E R x) = 0 := by
    rcases hext with h|h
    · have hh : IsLocalMin (fun t => total (g t)) 0 := by
        apply Eventually.of_forall
        intro t
        dsimp only
        rw [hg]
        exact h (hcl t)
      exact hh.hasDerivAt_eq_zero (total_deriv hd)
    have hh : IsLocalMax (fun t => total (g t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [hg]
      exact h (hcl t)
    exact hh.hasDerivAt_eq_zero (total_deriv hd)
  have hu (i) (hi : i ≠ 4) (hj : i ≠ 6) : velocity k m E R x i = 0 :=
    flat (hasDerivAt_pi.mp hd i) (total_deriv hd)
      (fun t => projection hk hm b hc hS hy hmargin _ _ (hcl t) (hcl 0) i hi hj) ht
  let v := velocity k m E R x
  have hr : v 4 + v 5 + v 6 + v 7 = 0 := congrFun
    (velocity_totals k m E R x (hS.totals x hx)) 1
  change v 6 + v 7 = 0 at ht
  have h₅ : v 5 = 0 := hu 5 (by norm_num) (by norm_num)
  have h₇ : v 7 = 0 := hu 7 (by norm_num) (by norm_num)
  change v = 0
  funext i
  have h₄ : v 4 = 0 := by linarith only [hr,ht,h₅]
  have h₆ : v 6 = 0 := by linarith only [ht,h₇]
  fin_cases i <;> first | exact h₄ | exact h₆ | exact hu _ (by norm_num) (by norm_num)

theorem collapse (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R) (hm : 0 ≤ m)
    (b : Budget k Y q) (hc : 0 < c) (hS : Core k m E R S)
    (hy : ∀ x ∈ S, x 6 ≤ Y) (hmargin : ∀ x ∈ S, margin k q c x)
    (hclosed : m = 0 → ∀ z ∈ S, 0 < W k z) : S.Subsingleton := by
  intro x hx y hz
  have hsteady (u) (hu : u ∈ S) (he : IsMinOn total S u ∨ IsMaxOn total S u) :=
    interior hk hE hR hm u (hS.totals u hu) (hS.nonneg u hu) (fun h => hclosed h u hu)
      (turning hk hm b hc hS hy hmargin u hu he)
  have cont : Continuous total := by unfold total; fun_prop
  obtain ⟨u,hu,hmin⟩ := hS.compact.exists_isMinOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨v,hv,hmax⟩ := hS.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  have hu' := hsteady u hu (Or.inl hmin)
  have hv' := hsteady v hv (Or.inr hmax)
  have huv : u = v := by
    rcases hm.eq_or_lt with he|he
    · subst m
      exact closed_unique k E R hk u v hu' hv' (hS.totals _ hu) (hS.totals _ hv)
    exact (Growth.unique_equilibrium hk he hE hR).unique hu' hv'
  subst v
  have ht : total x = total y := le_antisymm ((hmax hx).trans (hmin hz))
    ((hmax hz).trans (hmin hx))
  have he (i) (hi : i ≠ 4) (hj : i ≠ 6) : x i = y i := by
    have h := projection hk hm b hc hS hy hmargin _ _ hx hz i hi hj
    rw [ht,sub_self,abs_zero,mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals _ hx) 1
  have hr' : y 4 + y 5 + y 6 + y 7 = R := congrFun (hS.totals _ hz) 1
  unfold total at ht
  funext i
  have h₄ : x 4 = y 4 := by linarith only [hr,hr',ht,he 5 (by norm_num) (by norm_num)]
  have h₆ : x 6 = y 6 := by linarith only [ht,he 7 (by norm_num) (by norm_num)]
  fin_cases i <;> first | exact h₄ | exact h₆ | exact he _ (by norm_num) (by norm_num)

end LeanTheory.CRN.Design.Critical.Cut
