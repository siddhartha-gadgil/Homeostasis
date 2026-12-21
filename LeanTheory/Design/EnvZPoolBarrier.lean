/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZPoolRange
public import LeanTheory.Theory.Stability.LimitDecay
public import LeanTheory.Design.EnvZCluster

/-! # Boundary control for the undiluted sensor potential -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open Set Filter
open scoped Topology

/-- A scalar with nonpositive derivative above a level stays below the
larger of that level and its initial value. -/
theorem upper_barrier (f d : ℝ → ℝ) (a b M : ℝ) (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (d t) t)
    (hs : ∀ t ∈ Icc a b, M < f t → d t ≤ 0) :
    f b ≤ max M (f a) := by
  let S := Icc a b ∩ f ⁻¹' Iic (max M (f a))
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hsc : IsCompact S := by
    have hi := (isClosed_Iic (a := max M (f a))).preimage
      (continuousOn_iff_continuous_domRestrict.mp hc)
    convert hi.isCompact.image (continuous_subtype_val (p := fun t => t ∈ Icc a b)) using 1
    ext t
    simp [S, and_comm]
  obtain ⟨t,ht,hmax⟩ := hsc.exists_isMaxOn ⟨a,left_mem_Icc.mpr hab,le_max_right _ _⟩
    continuous_id.continuousOn
  have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc ht.1.1 le_rfl
  have hmono : AntitoneOn f (Icc t b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _) (hc.mono hsub)
    · exact fun r hr => (hd r (hsub (interior_subset hr))).hasDerivWithinAt
    intro r hr
    have h := hsub (interior_subset hr)
    apply hs r h
    by_contra! hx
    have hle : r ≤ t := hmax (show r ∈ S from ⟨h,hx.trans (le_max_left _ _)⟩)
    rw [interior_Icc] at hr
    exact hr.1.not_ge hle
  exact (hmono (left_mem_Icc.mpr ht.1.2) (right_mem_Icc.mpr ht.1.2) ht.1.2).trans ht.2

/-- Derivative of the compensated output along any differentiable path. -/
theorem Potential.derivative {q : Chain} {O : ℝ} (l : Potential q O)
    (y : ℝ → Fin 8 → ℝ) (v : Fin 8 → ℝ) (t : ℝ)
    (hd : ∀ i, HasDerivAt (fun s => y s i) (v i) t) :
    HasDerivAt (fun s => l.W (y s)) (l.W v) t := by
  exact (hd 6).sub ((((((hd 0).const_mul l.a).add
    ((hd 7).const_mul (l.a + (O + l.rate) / q.K - 1))).add
    ((hd 2).const_mul l.t)).add ((hd 3).const_mul l.p)).add ((hd 5).const_mul l.c))

/-- In a closed class with a positive equilibrium, the compensated output
stays a strict distance below its boundary value after any such start. -/
theorem closed_barrier (k : Fin 11 → ℝ) (E R : ℝ) (x : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (he : 0 < E) (hx : Growth.PositiveSteady k 0 E R x)
    (l : Potential (freeze k x hk hx.1) (k 10)) (tx : envzCons x = ![E, R])
    (y : ℝ → Fin 8 → ℝ) (hy : ∀ t, 0 < t → envzCons (y t) = ![E, R])
    (hn : ∀ t, 0 < t → ∀ i, 0 ≤ y t i)
    (hd : ∀ t, 0 < t → ∀ i, HasDerivAt (fun s => y s i) (Phase.velocity k 0 E R (y t) i) t)
    (a : ℝ) (ha : 0 < a) (hs : l.W (y a) < R + E) :
    ∀ z, MapClusterPt z atTop y → l.W z < R + E := by
  have hr := potential_rate k 0 E R x hk hx l tx
  rw [zero_mul] at hr
  have hz := (mul_eq_zero.mp hr).resolve_right he.ne'
  have h₀ : x 4 + x 5 + x 6 + x 7 = R := congrFun tx 1
  have h₁ : x 6 + E < R + E := by linarith [hx.1 4,hx.1 5,hx.1 7]
  have bound (b : ℝ) (hab : a ≤ b) : l.W (y b) ≤ max (x 6 + E) (l.W (y a)) := by
    apply upper_barrier (fun t => l.W (y t)) (fun t => l.W (Phase.velocity k 0 E R (y t)))
      a b _ hab
    · exact fun t ht => l.derivative _ _ _ (hd t (ha.trans_le ht.1))
    intro t ht high
    have hp := ha.trans_le ht.1
    have hh := potential_balance k 0 E R x (y t) hk hx.1 l (hy t hp)
    rw [hz] at hh
    have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le) _ (hn t hp) (hy t hp)).1
    have hgt : 0 < y t 6 - x 6 := by unfold Potential.W at high; linarith
    have hq := mul_pos (hk 8) (div_pos (hk 10) (add_pos (hk 9) (hk 10)))
    simp only [zero_mul,add_zero,zero_sub,zero_div] at hh
    rw [hh]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg hq.le (hn t hp 0)) hgt.le)
  intro z hcl
  have hc : IsClosed {u | l.W u ≤ max (x 6 + E) (l.W (y a))} :=
    isClosed_le (by unfold Potential.W Potential.L; fun_prop) continuous_const
  exact lt_of_le_of_lt (hc.mem_of_mapClusterPt hcl ((eventually_ge_atTop a).mono bound))
    (max_lt h₁ hs)


/-- Every prescribed-total state except the fully phosphorylated boundary
state has a strictly smaller compensated output. -/
theorem Potential.start {q : Chain} {O E R : ℝ} (l : Potential q O)
    (ho : 0 ≤ O) (hK : O ≤ q.K) (y : Fin 8 → ℝ)
    (hy : ∀ i, 0 ≤ y i) (ht : envzCons y = ![E, R]) (hs : y 6 < R ∨ y 3 < E) :
    l.W y < R + E := by
  have hl := (l.range ho hK y hy ht).1
  have he : y 0 + y 1 + y 2 + y 3 + y 5 + y 7 = E := congrFun ht 0
  have hr : y 4 + y 5 + y 6 + y 7 = R := congrFun ht 1
  unfold W
  by_contra! h
  have hz : y 6 = R := by linarith [hy 4,hy 5,hy 7]
  have h₅ : y 5 = 0 := by linarith [hy 4,hy 5,hy 7]
  have h₇ : y 7 = 0 := by linarith [hy 4,hy 5,hy 7]
  obtain ⟨ha,_,hc,hcp,hp,_,_⟩ := l.bounds ho
  have ht' : -1 < l.t := by
    apply lt_of_mul_lt_mul_left _ (add_pos q.hD q.hF).le
    linarith only [l.atp,l.nonneg,q.hD,mul_le_mul_of_nonneg_left (hc.trans hcp) q.hF.le]
  unfold L at h
  rw [h₅,h₇] at h
  have h₂ : y 2 = 0 := by
    by_contra hn
    have hh := lt_of_le_of_ne (hy 2) (Ne.symm hn)
    linarith only [h,he,h₅,h₇,hz,mul_lt_mul_of_pos_right ht' hh,
      mul_le_mul_of_nonneg_right (hc.trans hcp) (hy 3),mul_nonneg ha (hy 0),hy 0,hy 1]
  rw [h₂] at h
  linarith only [h,hz,hs.resolve_left hz.not_lt,
    mul_le_mul_of_nonneg_right (hc.trans hcp) (hy 3),mul_nonneg ha (hy 0)]

/-- A zero of free ADP-bound sensor on a complete nonnegative trajectory
forces the fully phosphorylated boundary state at zero dilution. -/
theorem boundary_value (k : Fin 11 → ℝ) (E R : ℝ) (x z : Fin 8 → ℝ)
    (hk : ∀ i, 0 < k i) (hE : 0 < E) (hx : Growth.PositiveSteady k 0 E R x)
    (tx : envzCons x = ![E, R]) (l : Potential (freeze k x hk hx.1) (k 10))
    (ht : envzCons z = ![E, R])
    (hn : ∀ i, 0 ≤ z i)
    (hd : ∀ i, z i = 0 → Phase.velocity k 0 E R z i = 0)
    (ha : z 0 = 0) : l.W z = R + E := by
  have h₀ := hd 0 ha
  simp only [Phase.velocity, Fin.isValue, envz_field, Nat.succ_eq_add_one, Nat.reduceAdd,
    ha, mul_zero, zero_add, zero_mul, sub_zero, zero_sub, neg_mul, add_zero,
    Matrix.cons_val_zero, sub_self] at h₀
  have h₁ : z 1 = 0 := by
    by_contra h
    linarith only [h₀,mul_pos (hk 1) (lt_of_le_of_ne (hn 1) (Ne.symm h)),
      mul_nonneg (hk 9).le (hn 7),mul_nonneg (hk 10).le (hn 7)]
  have h₇ : z 7 = 0 := by
    by_contra h
    linarith only [h₀,mul_pos (hk 9) (lt_of_le_of_ne (hn 7) (Ne.symm h)),
      mul_nonneg (hk 1).le (hn 1),mul_nonneg (hk 10).le (hn 7)]
  have e := hd 1 h₁
  simp only [Phase.velocity, Fin.isValue, envz_field, Nat.succ_eq_add_one, Nat.reduceAdd,
    ha, mul_zero, zero_add, h₁, add_zero, zero_mul, sub_zero, sub_self, zero_sub, neg_mul,
    Matrix.cons_val_one, Matrix.cons_val_zero] at e
  have h₂ : z 2 = 0 := by
    by_contra h
    linarith only [e,mul_pos (hk 3) (lt_of_le_of_ne (hn 2) (Ne.symm h)),
      mul_nonneg (hk 7).le (hn 5)]
  have h₅ : z 5 = 0 := by
    by_contra h
    linarith only [e,mul_pos (hk 7) (lt_of_le_of_ne (hn 5) (Ne.symm h)),
      mul_nonneg (hk 3).le (hn 2)]
  have he : z 0 + z 1 + z 2 + z 3 + z 5 + z 7 = E := congrFun ht 0
  have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun ht 1
  have h₃ : z 3 = E := by linarith
  have h₄ := hd 5 h₅
  simp only [Phase.velocity, Fin.isValue, envz_field, Nat.succ_eq_add_one, Nat.reduceAdd,
    neg_mul, h₅, mul_zero, add_zero, h₃, sub_zero, Matrix.cons_val, sub_self, mul_eq_zero,
    (hk 5).ne', hE.ne', or_self, false_or] at h₄
  have h₆ : z 6 = R := by linarith
  have hrate : l.rate = 0 := by
    have h := potential_rate k 0 E R x hk hx l tx
    rw [zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hE.ne'
  have hp := l.transfer
  rw [hrate] at hp
  have hpc := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (freeze k x hk hx.1).hg.ne')
  have hc := l.exit
  rw [hrate,hpc,sub_self,mul_zero,add_zero] at hc
  have hneg := (mul_eq_zero.mp hc).resolve_left (freeze k x hk hx.1).hJ.ne'
  simp [Potential.W,Potential.L,ha,h₂,h₃,h₅,h₆,h₇,hpc,show l.c = -1 by linarith]

end LeanTheory.CRN.Design.Sensor
