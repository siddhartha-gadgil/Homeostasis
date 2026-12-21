/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZTentSensor

/-! # Quantitative decay at an active sensor cut -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Tent

open Phase Sensor Set Filter

variable {k : Fin 11 → ℝ} {m E R D : ℝ} {y x : State} {s : Group}

def cap (E : ℝ) (y : State) (s : Group) :=
  width E (mass (pool y)) (mass (pool y) s) / (64 * E)

theorem pos_pool (hy : ∀ i, 0 < y i) (i : Label) : 0 < pool y i := by
  fin_cases i <;> exact hy _

theorem cap_bounds (hE : 0 < E) (hy : ∀ i, 0 < y i) (ht : envzCons y = ![E, R])
    (s : Group) : 0 ≤ cap E y s ∧ cap E y s ≤ mass (pool y) s ∧
      cap E y s ≤ E - mass (pool y) s := by
  have hr := mass_range (pos_pool hy) (total ht)
  obtain ⟨ha,hb⟩ := bounds (mass (pool y)) hr (hr s).1 (hr s).2
  rw [show Fintype.card Group = 64 by simp [Group,Label,Fintype.card_finset]] at hb
  norm_num at hb
  unfold cap
  refine ⟨div_nonneg ha (by positivity),?_,?_⟩ <;> rw [div_le_iff₀ (by positivity)]
  · linarith only [hb,sq_nonneg (mass (pool y) s)]
  linarith only [hb,sq_nonneg (E - mass (pool y) s)]

theorem complement (ht : envzCons y = ![E, R]) (s : Group) :
    mass (pool y) sᶜ = E - mass (pool y) s := by
  rw [← total ht]
  exact eq_sub_of_add_eq (by rw [add_comm]; exact Finset.sum_add_sum_compl _ _)

theorem trivial_cut (hE : 0 < E) (hy : ∀ i, 0 < y i) (ht : envzCons y = ![E, R])
    (hx : envzCons x = ![E, R]) (hz : cap E y s = 0) : mass (pool (x - y)) s = 0 := by
  have hp := pos_pool hy
  have hr := mass_range hp (total ht)
  have h : mass (pool y) s * (E - mass (pool y) s) ≤
      width E (mass (pool y)) (mass (pool y) s) := by
    apply le_trans _ (Finset.single_le_sum (f := fun t =>
      piece E (mass (pool y) t) (mass (pool y) s)) (fun t _ => le_min
      (mul_nonneg (sub_nonneg.mpr (hr t).2) (hr s).1)
      (mul_nonneg (hr t).1 (sub_nonneg.mpr (hr s).2))) (Finset.mem_univ s))
    unfold piece
    rw [mul_comm (E - _),min_self]
  have he := (div_eq_zero_iff.mp hz).resolve_right (mul_pos (by norm_num) hE).ne'
  by_cases hs : s = ∅
  · simp [hs,mass]
  by_cases hu : s = Finset.univ
  · rw [hu]
    apply total (R := 0)
    rw [map_sub,hx,ht,sub_self]
    funext i
    fin_cases i <;> rfl
  have hpos : 0 < mass (pool y) s := Finset.sum_pos (fun i _ => hp i)
    (Finset.nonempty_iff_ne_empty.mpr hs)
  have hc : 0 < mass (pool y) sᶜ := Finset.sum_pos (fun i _ => hp i)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa using hu))
  rw [complement ht] at hc
  exact ((mul_pos hpos hc).not_ge (h.trans he.le)).elim

def Controlled (E D : ℝ) (y x : State) :=
  ∀ s, mass (pool (x - y)) s ≤ D * cap E y s

theorem Controlled.relative (h : Controlled E D y x) (hE : 0 < E) (hD : 0 ≤ D)
    (hy : ∀ i, 0 < y i) (ht : envzCons y = ![E, R]) (hx : envzCons x = ![E, R])
    (i : Label) : |pool x i - pool y i| ≤ D * pool y i := by
  have ht' : envzCons (x - y) = ![0,0] := by
    rw [map_sub,hx,ht,sub_self]
    funext j
    fin_cases j <;> rfl
  have he : mass (pool (x - y)) {i} = pool x i - pool y i := by
    simp only [mass,Finset.sum_singleton]
    fin_cases i <;> rfl
  have hh := (h {i}).trans (mul_le_mul_of_nonneg_left (cap_bounds hE hy ht {i}).2.1 hD)
  have hl := (h {i}ᶜ).trans (mul_le_mul_of_nonneg_left (cap_bounds hE hy ht {i}ᶜ).2.2 hD)
  rw [complement ht',complement ht,he,sub_sub_cancel,zero_sub] at hl
  rw [he] at hh
  simp only [mass,Finset.sum_singleton] at hl hh
  exact abs_le.mpr ⟨by linarith only [hl],hh⟩


theorem loss (ht : envzCons y = ![E, R]) {v : Label → ℝ}
    (hi : ∀ i ∈ s, D * pool y i ≤ v i) (ho : ∀ i ∉ s, v i ≤ -(D * pool y i))
    (hD : 0 ≤ D) (hb : cap E y s ≤ mass (pool y) s)
    (hc : cap E y s ≤ E - mass (pool y) s) :
    (∑ i, edge s i 1 (v i)) ≤ -(D * cap E y s) := by
  by_cases h : (1 : Label) ∈ s
  · have he : (∑ i, edge s i 1 (v i)) = ∑ i ∈ sᶜ, v i := by
      rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ sᶜ)
        (f := fun i => edge s i 1 (v i)) (by
          intro i _ hn
          by_contra h'
          simp at h'
          simp [edge,flag,h,h'] at hn)]
      simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
      apply Finset.sum_congr rfl
      intro i hi'
      simp [edge,flag,h,Finset.mem_compl.mp hi']
    rw [he]
    rw [← complement ht] at hc
    apply le_trans _ (neg_le_neg (mul_le_mul_of_nonneg_left hc hD))
    unfold mass
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i hi' => ho i (Finset.mem_compl.mp hi'))
  have he : (∑ i, edge s i 1 (v i)) = -mass v s := by
    simp [edge,flag,h,mass,ite_mul]
  rw [he,neg_le_neg_iff]
  apply le_trans (mul_le_mul_of_nonneg_left hb hD)
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum hi

theorem active (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E)
    (hy : Growth.PositiveSteady k m E R y) (ht : envzCons x = ![E, R])
    (hD : 0 < D) (hd : Controlled E D y x) (he : mass (pool (x - y)) s = D * cap E y s)
    (hex : Exposure y x (D / 256)) :
    mass (pool (velocity k m E R x)) s ≤ -(m / 128) * mass (pool (x - y)) s := by
  have ht' := equilibrium_totals hm y hy.2
  let c := D / (64 * E)
  have hc : 0 < c := by unfold c; positivity
  have eq (t) : c * width E (mass (pool y)) (mass (pool y) t) = D * cap E y t := by
    unfold c cap
    ring
  obtain ⟨a,ha,hb⟩ := separation (E := E) (d := pool (x - y)) (pos_pool hy.1) hc.le s
    (fun t => by rw [eq,eq,he]; linarith only [hd t])
  have ce : c * E / 2 = D / 128 := by unfold c; field_simp; ring
  rw [ce] at ha hb
  have hi (i) (h : i ∈ s) : (a + D / 256) * pool y i < pool (x - y) i :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (pos_pool hy.1 i)) (ha i h)
  have ho (i) (h : i ∉ s) : pool (x - y) i < (a - D / 256) * pool y i :=
    lt_of_le_of_lt (hb i h) (mul_lt_mul_of_pos_right (by linarith) (pos_pool hy.1 i))
  apply (residual hk hm hy x ht (by positivity) hex s a hi ho).trans
  rw [he,show -(m / 128) * (D * cap E y s) = m * (-(D / 128 * cap E y s)) by ring]
  apply mul_le_mul_of_nonneg_left _ hm.le
  have he' (i) : pool (x - y) i = pool x i - pool y i := by fin_cases i <;> rfl
  exact loss ht' (fun i h => by linarith only [he' i,ha i h])
    (fun i h => by linarith only [he' i,hb i h]) (by positivity)
    (cap_bounds hE hy.1 ht' s).2.1 (cap_bounds hE hy.1 ht' s).2.2

end LeanTheory.CRN.Design.Critical.Tent
