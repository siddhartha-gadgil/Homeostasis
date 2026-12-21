/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCutTent

/-! # Sensor response to relative association inputs -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Tent

open Phase Sensor Set Filter

abbrev Label := Fin 6
abbrev Group := Finset Label

def pool (x : State) : Label → ℝ := ![x 0, x 1, x 2, x 3, x 5, x 7]

def flag (s : Group) (i : Label) : ℝ := if i ∈ s then 1 else 0

def edge (s : Group) (i j : Label) (v : ℝ) := (flag s j - flag s i) * v

theorem expand (s : Group) (x : State) :
    mass (pool x) s = flag s 0 * x 0 + flag s 1 * x 1 + flag s 2 * x 2 +
      flag s 3 * x 3 + flag s 4 * x 5 + flag s 5 * x 7 := by
  have he : mass (pool x) s = ∑ i, flag s i * pool x i := by
    simp [flag,mass,ite_mul]
  rw [he]
  norm_num [Fin.sum_univ_succ,pool]
  ring

theorem total {x : State} {E R : ℝ} (ht : envzCons x = ![E, R]) :
    mass (pool x) Finset.univ = E := by
  rw [expand]
  norm_num [flag]
  exact congrFun ht 0

theorem down {s : Group} {i : Label} {v : ℝ} (hi : i ∈ s → 0 < v)
    (ho : i ∉ s → v < 0) (j : Label) : edge s i j v ≤ 0 := by
  by_cases h : i ∈ s
  · by_cases g : j ∈ s
    · simp [edge,flag,h,g]
    simpa [edge,flag,h,g] using (hi h).le
  by_cases g : j ∈ s
  · simpa [edge,flag,h,g] using (ho h).le
  simp [edge,flag,h,g]

theorem reset {s : Group} {v : Label → ℝ} (hi : ∀ i ∈ s, 0 < v i)
    (ho : ∀ i ∉ s, v i < 0) (hn : s.Nonempty) (hu : s ≠ Finset.univ) :
    (∑ i, edge s i 1 (v i)) < 0 := by
  apply Finset.sum_neg'
  · intro i _
    exact down (hi i) (ho i) 1
  by_cases h : (1 : Label) ∈ s
  · obtain ⟨i,hi'⟩ : ∃ i, i ∉ s := by
      by_contra! hh
      exact hu (Finset.eq_univ_of_forall hh)
    exact ⟨i,Finset.mem_univ _,by simpa [edge,flag,h,hi'] using ho i hi'⟩
  obtain ⟨i,hi'⟩ := hn
  exact ⟨i,Finset.mem_univ _,by simpa [edge,flag,h,hi'] using hi i hi'⟩

variable {k : Fin 11 → ℝ} {m E R δ : ℝ} {S : Set State} {y : State}

theorem balance (k : Fin 11 → ℝ) (m : ℝ) (s : Group) (x : State)
    (ht : envzCons x = ![E, R]) :
    mass (pool (velocity k m E R x)) s =
      k 0 * edge s 0 1 (x 0) + k 1 * edge s 1 0 (x 1) +
      k 2 * edge s 1 2 (x 1) + k 3 * edge s 2 1 (x 2) +
      k 4 * edge s 2 3 (x 2) + k 5 * edge s 3 4 (x 3 * x 4) +
      k 6 * edge s 4 3 (x 5) + k 7 * edge s 4 1 (x 5) +
      k 8 * edge s 0 5 (x 0 * x 6) + (k 9 + k 10) * edge s 5 0 (x 7) +
      m * ∑ i, edge s i 1 (pool x i) := by
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
  rw [expand,← he]
  norm_num [velocity,envz_field,edge,Fin.sum_univ_succ,pool]
  ring


def Exposure (y x : State) (δ : ℝ) :=
  |x 3 * (x 4 - y 4)| ≤ δ * y 3 * y 4 ∧ |x 0 * (x 6 - y 6)| ≤ δ * y 0 * y 6

private theorem bind_down {s : Group} {i : Label} {X Y U V a : ℝ}
    (hv : 0 < V) (he : |X * (U - V)| ≤ δ * Y * V)
    (hi : i ∈ s → (a + δ) * Y < X - Y)
    (ho : i ∉ s → X - Y < (a - δ) * Y) (j : Label) :
    edge s i j (X * U - (1 + a) * (Y * V)) ≤ 0 := by
  apply down
  · intro h
    linarith only [mul_lt_mul_of_pos_right (hi h) hv,(abs_le.mp he).1]
  intro h
  linarith only [mul_lt_mul_of_pos_right (ho h) hv,(abs_le.mp he).2]

theorem residual (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (x : State) (ht : envzCons x = ![E, R])
    (hδ : 0 ≤ δ) (hex : Exposure y x δ) (s : Group) (a : ℝ)
    (hi : ∀ i ∈ s, (a + δ) * pool y i < pool (x - y) i)
    (ho : ∀ i ∉ s, pool (x - y) i < (a - δ) * pool y i) :
    mass (pool (velocity k m E R x)) s ≤
      m * ∑ i, edge s i 1 (pool x i - (1+a) * pool y i) := by
  have ht' := equilibrium_totals hm y hy.2
  let v := fun i => pool x i - (1+a) * pool y i
  have hp (i : Label) : 0 < pool y i := by fin_cases i <;> exact hy.1 _
  have hb (i : Label) : pool (x - y) i = pool x i - pool y i := by fin_cases i <;> rfl
  have h₁ (i) (h : i ∈ s) : 0 < v i := by
    unfold v
    linarith only [hi i h,hb i,mul_nonneg hδ (hp i).le]
  have h₂ (i) (h : i ∉ s) : v i < 0 := by
    unfold v
    linarith only [ho i h,hb i,mul_nonneg hδ (hp i).le]
  have h₃ (i j : Label) := down (h₁ i) (h₂ i) j
  have h₅ := bind_down (X := x 3) (Y := y 3) (a := a) (hy.1 4) hex.1 (hi 3) (ho 3) 4
  have h₈ := bind_down (X := x 0) (Y := y 0) (a := a) (hy.1 6) hex.2 (hi 0) (ho 0) 5
  have hr : (∑ i, edge s i 1 (v i)) = (∑ i, edge s i 1 (pool x i)) -
      (1+a) * ∑ i, edge s i 1 (pool y i) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold edge v
    ring
  rw [show (∑ i, edge s i 1 (pool x i - (1+a) * pool y i)) = _ from hr]
  have hy' := balance k m s y ht'
  rw [show velocity k m E R y = 0 from funext hy.2,expand] at hy'
  norm_num at hy'
  rw [balance k m s x ht]
  have hneg (l : ℝ) (hl : 0 < l) (i j : Label) :=
    mul_nonpos_of_nonneg_of_nonpos hl.le (h₃ i j)
  have hneg' := mul_nonpos_of_nonneg_of_nonpos (hk 5).le h₅
  have hneg'' := mul_nonpos_of_nonneg_of_nonpos (hk 8).le h₈
  have h₀ := hneg _ (hk 0) 0 1
  have h₁' := hneg _ (hk 1) 1 0
  have h₂' := hneg _ (hk 2) 1 2
  have h₃' := hneg _ (hk 3) 2 1
  have h₄ := hneg _ (hk 4) 2 3
  have h₆ := hneg _ (hk 6) 4 3
  have h₇ := hneg _ (hk 7) 4 1
  have h₉ := hneg _ (add_pos (hk 9) (hk 10)) 5 0
  simp only [v,edge] at h₀ h₁' h₂' h₃' h₄ h₆ h₇ h₉ hy' hneg' hneg'' ⊢
  norm_num [pool] at h₀ h₁' h₂' h₃' h₄ h₆ h₇ h₉
  linarith only [congrArg (fun z => (1+a) * z) hy',h₀,h₁',h₂',h₃',h₄,h₆,h₇,h₉,
    hneg',hneg'']

theorem falling (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hy : Growth.PositiveSteady k m E R y) (x : State) (ht : envzCons x = ![E, R])
    (hδ : 0 ≤ δ) (hex : Exposure y x δ) (s : Group) (hs : 0 < mass (pool (x - y)) s)
    (hd : mass (pool (velocity k m E R x)) s = 0) (a : ℝ)
    (hi : ∀ i ∈ s, (a + δ) * pool y i < pool (x - y) i)
    (ho : ∀ i ∉ s, pool (x - y) i < (a - δ) * pool y i) : False := by
  have ht' := equilibrium_totals hm y hy.2
  have hn : s.Nonempty := by
    by_contra! h
    simp [h,mass] at hs
  have hu : s ≠ Finset.univ := by
    intro h
    rw [h,expand] at hs
    norm_num [flag] at hs
    have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun ht 0
    have he' : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht' 0
    linarith only [he,he',hs]
  let v := fun i => pool x i - (1+a) * pool y i
  have hp (i : Label) : 0 < pool y i := by fin_cases i <;> exact hy.1 _
  have hb (i : Label) : pool (x - y) i = pool x i - pool y i := by fin_cases i <;> rfl
  have h₁ (i) (h : i ∈ s) : 0 < v i := by
    unfold v
    linarith only [hi i h,hb i,mul_nonneg hδ (hp i).le]
  have h₂ (i) (h : i ∉ s) : v i < 0 := by
    unfold v
    linarith only [ho i h,hb i,mul_nonneg hδ (hp i).le]
  have h := residual hk hm hy x ht hδ hex s a hi ho
  exact (lt_irrefl 0) (hd ▸ h.trans_lt (mul_neg_of_pos_of_neg hm (reset h₁ h₂ hn hu)))


theorem sensor_bound (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hδ : 0 ≤ δ) (hex : ∀ x ∈ S, Exposure y x δ) (x) (hx : x ∈ S) (s : Group) :
    mass (pool (x - y)) s ≤ 2 * δ / E * width E (mass (pool y)) (mass (pool y) s) := by
  have ht := equilibrium_totals hm y hy.2
  have hw (i : Label) : 0 < pool y i := by fin_cases i <;> exact hy.1 _
  apply comparison (d := fun z => pool (z-y)) (v := fun z => pool (velocity k m E R z))
    hE hw (total ht) hδ hS.compact _ _ _ x hx s
  · intro t
    simp only [expand]
    fun_prop
  · intro z hz t
    obtain ⟨g,hg,hc,hd⟩ := hS.lift z hz
    refine ⟨g,hg,hc,?_⟩
    have h := (hd 0).sub_const y
    rw [hg] at h
    have h' := hasDerivAt_pi.mp h
    simp only [expand]
    exact ((((((h' 0).const_mul _).add ((h' 1).const_mul _)).add ((h' 2).const_mul _)).add
      ((h' 3).const_mul _)).add ((h' 5).const_mul _)).add ((h' 7).const_mul _)
  exact fun z hz => falling hk hm hy z (hS.totals _ hz) hδ (hex z hz)

theorem uniform_bound (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (hS : Core k m E R S)
    (hδ : 0 ≤ δ) (hex : ∀ x ∈ S, Exposure y x δ) (x) (hx : x ∈ S) (s : Group) :
    |mass (pool (x - y)) s| ≤ 32 * δ * E := by
  have ht := equilibrium_totals hm y hy.2
  have hw (i : Label) : 0 < pool y i := by fin_cases i <;> exact hy.1 _
  have hb (t : Group) : mass (pool (x - y)) t ≤ 32 * δ * E := by
    have hr := mass_range hw (total ht)
    have hu := (bounds (mass (pool y)) hr (hr t).1 (hr t).2).2
    rw [show Fintype.card Group = 64 by simp [Group,Label,Fintype.card_finset]] at hu
    norm_num at hu
    apply (sensor_bound hk hm hE hy hS hδ hex x hx t).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ hE]
    have h : width E (mass (pool y)) (mass (pool y) t) ≤ 16 * E ^ 2 := by
      linarith only [hu,sq_nonneg (E - 2 * mass (pool y) t)]
    linarith only [mul_le_mul_of_nonneg_left h hδ]
  have hsum : mass (pool (x - y)) s + mass (pool (x - y)) sᶜ = 0 := by
    unfold mass
    rw [Finset.sum_add_sum_compl]
    apply total (R := 0)
    rw [map_sub,hS.totals _ hx,ht,sub_self]
    funext i
    fin_cases i <;> rfl
  exact abs_le.mpr ⟨by linarith only [hsum,hb sᶜ],hb s⟩

end LeanTheory.CRN.Design.Critical.Tent
