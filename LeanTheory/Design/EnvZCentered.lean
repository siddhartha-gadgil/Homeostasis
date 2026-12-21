/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZFeedbackInputs

/-! # Centered sensor observables on the conserved simplex -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Sensor

open MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (ν : Measure Y) [IsFiniteMeasure ν]

/-- Center the coefficients of a linear observable at the midpoint
of their interval, using the exact vanishing of the sum of deviations. -/
theorem centered (d : Fin 6 → C(Y, ℝ)) (f : C(Y, ℝ)) (w c : Fin 6 → ℝ)
    (a b E T : ℝ) (he : ∑ i, w i = E)
    (hc : ∀ i, a ≤ c i ∧ c i ≤ b) (hs : ∀ z, ∑ i, d i z = 0)
    (hf : ∀ z, f z = ∑ i, c i * d i z)
    (hd : ∀ i, size ν (d i) ≤ w i * T) :
    size ν f ≤ (b - a) * E * T / 2 := by
  let m := (a + b) / 2
  have h₀ : f = ∑ i, (c i - m) • d i := by
    ext1 z
    rw [hf,ContinuousMap.sum_apply]
    simp only [ContinuousMap.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,
      ← Finset.mul_sum,hs,mul_zero,sub_zero]
  rw [h₀,size,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i, (b - a) / 2 * (w i * T) := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      have h : |c i - m| ≤ (b - a) / 2 := by
        unfold m
        rw [abs_le]
        constructor <;> linarith [(hc i).1,(hc i).2]
      exact mul_le_mul h (hd i) (norm_nonneg _) ((abs_nonneg _).trans h)
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul,he]; ring

/-- Sensor deviations in the chain ordering. -/
def deviations (x : Fin 8 → ℝ) (y : C(Y, Fin 8 → ℝ)) (i : Fin 6) : C(Y, ℝ) :=
  ⟨fun z => y z (index i) - x (index i),by fun_prop⟩

/-- Midrange estimates for L, M and the difference M−L. -/
theorem potential_norms {q : Chain} {O : ℝ} (l : Potential q O) (ho : 0 ≤ O)
    (hK : O ≤ q.K) (x : Fin 8 → ℝ) (y : C(Y, Fin 8 → ℝ)) (E R T : ℝ)
    (tx : envzCons x = ![E, R])
    (ty : ∀ z, envzCons (y z) = ![E, R])
    (L M : C(Y, ℝ)) (hL : ∀ z, L z = l.L (y z) - l.L x)
    (hM : ∀ z, M z = l.M (y z) - l.M x)
    (hd : ∀ i, size ν (deviations x y i) ≤ x (index i) * T) :
    let B := (1 + competition q + l.rate / q.K) * E
    size ν L ≤ B * T / 2 ∧ size ν M ≤ (B + E) * T / 2 ∧ size ν (M - L) ≤ E * T / 2 := by
  intro B
  have he : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun tx 0
  have hw : ∑ i, x (index i) = E := by
    simp [index,Fin.sum_univ_succ]
    linarith
  have hs (z : Y) : ∑ i, deviations x y i z = 0 := by
    have he' : y z 0 + y z 1 + y z 2 + y z 3 + y z 5 + y z 7 = E := congrFun (ty z) 0
    simp [deviations,index,Fin.sum_univ_succ]
    linarith
  obtain ⟨ha,ha',hc,hcp,hp,ht₁,ht₂⟩ := l.bounds ho
  have h₁ := div_nonneg ho q.hK.le
  have h₂ := (div_le_one q.hK).mpr hK
  have h₃ := div_nonneg l.nonneg q.hK.le
  let U := competition q + l.rate / q.K
  let H := l.a + (O + l.rate) / q.K
  have hH : 0 ≤ H ∧ H ≤ 1 + U := by
    unfold H U
    rw [add_div]
    constructor <;> linarith
  have hu : 0 ≤ U := add_nonneg (ha.trans ha') h₃
  have hu' : l.a ≤ U := ha'.trans (le_add_of_nonneg_right h₃)
  have bound := fun f c a b h j => centered ν (deviations x y) f (x ∘ index) c
    a b E T hw h hs j hd
  refine ⟨?_,?_,?_⟩
  · rw [show B = (U - -1) * E by unfold B U; ring]
    apply bound L ![0,l.a,H-1,l.t,l.p,l.c] (-1) U
    · intro i
      fin_cases i <;> constructor <;> norm_num <;> linarith
    · intro z
      rw [hL]
      simp [deviations,index,Fin.sum_univ_succ,Potential.L,H]
      ring
  · rw [show B + E = (1 + U - -1) * E by unfold B U; ring]
    apply bound M ![0,l.a,H,l.t,l.p,l.c+1] (-1) (1+U)
    · intro i
      fin_cases i <;> constructor <;> norm_num <;> linarith
    · intro z
      rw [hM]
      simp [deviations,index,Fin.sum_univ_succ,Potential.M,Potential.L,H]
      ring
  · have h := bound (M-L) ![0,0,1,0,0,1] 0 1 (by intro i; fin_cases i <;> norm_num)
      (by
        intro z
        rw [ContinuousMap.sub_apply,hM,hL]
        simp [deviations,index,Fin.sum_univ_succ,Potential.M]
        ring)
    simpa using h


/-- An error proportional to a relative sensor deviation costs the
pointwise coefficient bound times the common relative norm bound. -/
theorem error_norm (d e : C(Y, ℝ)) (w T C : ℝ) (hw : 0 < w) (hc : 0 ≤ C)
    (hd : size ν d ≤ w * T) (he : ∀ z, |e z| ≤ C * (|d z| / w)) :
    size ν e ≤ C * T := by
  have hs : size ν e ≤ C / w * size ν d := by
    rw [← size_smul ν _ _ (div_nonneg hc hw.le)]
    apply le_of_sq_le_sq _ (show 0 ≤ size ν ((C / w) • d) from norm_nonneg _)
    rw [size_sq,size_sq]
    have hi (f : C(Y, ℝ)) : Integrable (fun z => f z ^ 2) ν :=
      (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    apply integral_mono (hi _) (hi _)
    intro z
    dsimp only
    rw [ContinuousMap.smul_apply,smul_eq_mul,← sq_abs (e z),← sq_abs (_ * _),abs_mul,
      abs_of_nonneg (div_nonneg hc hw.le)]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact he z
  refine hs.trans ((mul_le_mul_of_nonneg_left hd (div_nonneg hc hw.le)).trans_eq ?_)
  rw [← mul_assoc,div_mul_cancel₀ _ hw.ne']

/-- Both multiplicative input errors on a set with known free pool ranges. -/
theorem product_norms (x : Fin 8 → ℝ) (y : C(Y, Fin 8 → ℝ)) (T U V : ℝ)
    (hx : ∀ i, 0 < x i) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hy : ∀ z, |y z 6 - x 6| ≤ U ∧ |y z 4 - x 4| ≤ V)
    (A P : C(Y, ℝ)) (hA : ∀ z, A z = errorH x (y z)) (hP : ∀ z, P z = errorP x (y z))
    (hd : ∀ i, size ν (deviations x y i) ≤ x (index i) * T) :
    size ν A ≤ U * T ∧ size ν P ≤ V * T := by
  constructor
  · apply error_norm ν (deviations x y 1) _ _ _ _ (hx 0) hu (hd 1)
    intro z
    rw [hA,errorH,abs_mul,abs_div,abs_of_pos (hx 0),mul_comm]
    exact mul_le_mul_of_nonneg_right (hy z).1 (div_nonneg (abs_nonneg _) (hx 0).le)
  · apply error_norm ν (deviations x y 4) _ _ _ _ (hx 3) hv (hd 4)
    intro z
    rw [hP,errorP,abs_mul,abs_div,abs_of_pos (hx 3),abs_sub_comm (x 4),mul_comm]
    exact mul_le_mul_of_nonneg_right (hy z).2 (div_nonneg (abs_nonneg _) (hx 3).le)

end LeanTheory.CRN.Design.Sensor
