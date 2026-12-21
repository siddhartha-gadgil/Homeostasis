/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZCentered

/-! # Centering with a separate allowance for the two ADP-side coefficients -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure Y) [IsFiniteMeasure ν]

theorem weighted_center (d : Fin 6 → C(Y, ℝ)) (f : C(Y, ℝ)) (w c : Fin 6 → ℝ)
    (a b E T : ℝ) (he : ∑ i, w i = E)
    (r : Fin 6 → ℝ) (hc : ∀ i, a - r i ≤ c i ∧ c i ≤ b + r i)
    (hu : ∀ i, 0 ≤ r i) (hs : ∀ z, ∑ i, d i z = 0)
    (hf : ∀ z, f z = ∑ i, c i * d i z)
    (hd : ∀ i, size ν (d i) ≤ w i * T) :
    size ν f ≤ ((b - a) * E + 2 * ∑ i, r i * w i) * T / 2 := by
  let m := (a + b) / 2
  have h₀ : f = ∑ i, (c i - m) • d i := by
    ext1 z
    rw [hf,ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hs,mul_zero,sub_zero]
  rw [h₀,size,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, ((b - a) / 2 + r i) * (w i * T) := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      have hr : 0 ≤ r i := hu i
      have h : |c i - m| ≤ (b - a) / 2 + r i := by
        have hi : c i ≤ b + r i := (hc i).2
        unfold m
        rw [abs_le]
        constructor <;> linarith only [hr,hi,(hc i).1]
      exact mul_le_mul h (hd i) (norm_nonneg _) ((abs_nonneg _).trans h)
    _ = _ := by
      simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,mul_assoc]
      simp only [← mul_assoc,← Finset.sum_mul,he]
      ring

def Width {q : Chain} {O : ℝ} (l : Potential q O) (x : Fin 8 → ℝ) (E B : ℝ) :=
  (1 + l.a + l.extra) * E ≤ B ∨
    (E + 2 * (l.a + l.extra) * (x 0 + x 7) ≤ B ∨
      E + 2 * l.a * (x 0 + x 7) + 2 * l.extra * x 7 ≤ B ∨
      E + l.a * E + 2 * l.extra * x 7 ≤ B) ∨
    (E + 2 * (l.a + l.extra) * (E - (x 0 + x 7)) + 2 * l.extra * x 0 ≤ B)

theorem width_norms {q : Chain} {O : ℝ} (l : Potential q O) (ho : 0 ≤ O)
    (hK : O ≤ q.K) (x : Fin 8 → ℝ) (y : C(Y, Fin 8 → ℝ)) (E R T B : ℝ)
    (tx : envzCons x = ![E, R]) (ty : ∀ z, envzCons (y z) = ![E, R])
    (L M : C(Y, ℝ)) (hL : ∀ z, L z = l.L (y z) - l.L x)
    (hM : ∀ z, M z = l.M (y z) - l.M x)
    (hd : ∀ i, size ν (deviations x y i) ≤ x (index i) * T)
    (hB : Width l x E B) (ht : 0 ≤ T) :
    size ν L ≤ B * T / 2 ∧ size ν M ≤ (B + E) * T / 2 ∧ size ν (M - L) ≤ E * T / 2 := by
  obtain ⟨hl,hm,hg⟩ := potential_norms ν l ho hK x y E R T tx ty L M hL hM hd
  rcases hB with hB|hB
  · exact ⟨hl.trans (by gcongr),hm.trans (by gcongr),hg⟩
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hw : ∑ i, x (index i) = E := by
    simp [index,Fin.sum_univ_succ]
    linarith
  have hs (z : Y) : ∑ i, deviations x y i z = 0 := by
    have he' : y z 0 + y z 1 + y z 2 + y z 3 + y z 5 + y z 7 = E := congrFun (ty z) 0
    simp [deviations,index,Fin.sum_univ_succ]
    linarith
  obtain ⟨ha,_,hc,hcp,hp,ht₁,ht₂⟩ := l.bounds ho
  let U := l.a + l.extra
  let H := l.a + (O + l.rate) / q.K
  have h₃ : 0 ≤ l.extra := le_max_left _ _
  have hH : 0 ≤ H ∧ H ≤ 1 + U := by
    have h : (O + l.rate) / q.K - 1 ≤ l.extra := le_max_right _ _
    exact ⟨add_nonneg ha (div_nonneg (add_nonneg ho l.nonneg) q.hK.le),
      by unfold H U; linarith only [h]⟩
  have hu : 0 ≤ U := add_nonneg ha h₃
  have hu' : l.a ≤ U := le_add_of_nonneg_right h₃
  have hh₀ : l.a ≤ H := le_add_of_nonneg_right (div_nonneg (add_nonneg ho l.nonneg) q.hK.le)
  have hU : U ≤ H := by
    unfold U H
    exact add_le_add le_rfl (max_le (div_nonneg (add_nonneg ho l.nonneg) q.hK.le)
      (sub_le_self _ zero_le_one))
  have hUa : U = l.a + l.extra := rfl
  have choose : ∃ (m b : ℝ) (r : Fin 6 → ℝ), (∀ i, 0 ≤ r i) ∧
      (b - (m - 1)) * E + 2 * (∑ i, r i * x (index i)) ≤ B ∧
      (∀ i, m-1-r i ≤ (![0,l.a,H-1,l.t,l.p,l.c] : Fin 6 → ℝ) i ∧
        (![0,l.a,H-1,l.t,l.p,l.c] : Fin 6 → ℝ) i ≤ b+r i) ∧
      (∀ i, m-1-r i ≤ (![0,l.a,H,l.t,l.p,l.c+1] : Fin 6 → ℝ) i ∧
        (![0,l.a,H,l.t,l.p,l.c+1] : Fin 6 → ℝ) i ≤ b+1+r i) := by
    rcases hB with (h|h|h)|h
    · refine ⟨0,0,![0,U,U,0,0,0],?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> norm_num <;> assumption
      · simp [Fin.sum_univ_succ,index,U]; linarith only [h]
      all_goals intro i; fin_cases i <;> constructor <;> norm_num <;> linarith
    · refine ⟨0,0,![0,l.a,U,0,0,0],?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> norm_num <;> assumption
      · simp [Fin.sum_univ_succ,index,U]; linarith only [h]
      all_goals intro i; fin_cases i <;> constructor <;> norm_num <;> linarith
    · refine ⟨0,l.a,![0,0,l.extra,0,0,0],?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> norm_num; assumption
      · simp [Fin.sum_univ_succ,index]; linarith only [h]
      all_goals intro i; fin_cases i <;> constructor <;> norm_num <;> linarith
    · refine ⟨U,U,![U,l.extra,0,U,U,U],?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> norm_num <;> assumption
      · simp [Fin.sum_univ_succ,index,U]
        linarith only [h,congrArg (fun z => (l.a+l.extra) * z) he]
      all_goals intro i; fin_cases i <;> constructor <;> norm_num <;> linarith
  obtain ⟨m,b,r,hr,hwidth,h₁,h₂⟩ := choose
  have bound := fun f c b h j => weighted_center ν (deviations x y) f (x ∘ index) c
    (m-1) b E T hw r h hr hs j hd
  refine ⟨?_,?_,hg⟩
  · apply (bound L _ b h₁ ?_).trans
    · simp only [Function.comp_apply]
      linarith only [mul_le_mul_of_nonneg_right hwidth ht]
    · intro z
      rw [hL]
      simp [deviations,index,Fin.sum_univ_succ,Potential.L,H]
      ring
  · apply (bound M _ (b+1) h₂ ?_).trans
    · simp only [Function.comp_apply]
      linarith only [mul_le_mul_of_nonneg_right hwidth ht]
    · intro z
      rw [hM]
      simp [deviations,index,Fin.sum_univ_succ,Potential.M,Potential.L,H]
      ring

end LeanTheory.CRN.Design.Sensor
