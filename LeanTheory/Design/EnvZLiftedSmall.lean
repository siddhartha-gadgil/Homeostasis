/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedRapid

/-! # All positive growth rates for small protein totals -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Set Real

variable {k : Fin 11 → ℝ} {m E R : ℝ} {θ U : ℝ} {y : State}

/-- A concentration comparison uniform in growth and transfer kinetics. -/
theorem small_totals (hk : ∀ i, 0 < k i) (hE : 0 < E) (hR : 0 < R)
    (htotal : (9 / Growth.Y k + 9 * k 8 / (k 9 + k 10)) * (R + E) < 1)
    (ha : 2 * k 8 * R ≤ k 0 * ratio k) : ∀ m, 0 < m → Global k m E R := by
  intro m hm
  obtain ⟨y,hy⟩ := Growth.equilibrium_exists hk hm hE hR
  have htot := equilibrium_totals hm y hy.2
  have h₁ : y 4 + y 5 + y 6 + y 7 = R := congrFun htot 1
  have h₂ : y 6 ≤ R := by linarith only [h₁,hy.1 4,hy.1 5,hy.1 7]
  let K := k 9 + k 10
  let θ := y 6 / Growth.Y k
  let c := 1 + 2 * (k 8 * Growth.Y k) / K
  have hK : 0 < K := add_pos (hk 9) (hk 10)
  have hy' := Growth.Y_pos hk
  have hv := mul_pos (hk 8) hy'
  have hθ : θ * Growth.Y k = y 6 := div_mul_cancel₀ _ hy'.ne'
  have hθ' : 0 < θ := div_pos (hy.1 6) hy'
  have hb : 2 * θ ≤ β k := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [ha,(identities hk).2.2,congrArg (fun u => k 8 * u) hθ,
      mul_le_mul_of_nonneg_left h₂ (hk 8).le]
  have ht : 2 * θ ≤ 1 := hb.trans (by
    unfold β
    rw [div_le_iff₀ hK]
    linarith only [hk 9])
  have hc : c * K = K + 2 * (k 8 * Growth.Y k) := by
    unfold c
    rw [add_mul,one_mul,div_mul_cancel₀ _ hK.ne']
  have hw₁ := div_pos (by norm_num : (0:ℝ) < 9) hy'
  have hw₂ := div_pos (mul_pos (by norm_num : (0:ℝ) < 9) (hk 8)) hK
  have hs : 9 * k 8 * (R + E) ≤ K := by
    have h : 9 * k 8 / K * (R + E) ≤ 1 := by
      linarith only [htotal,mul_pos hw₁ (add_pos hR hE)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hK,one_mul] at h
    exact h
  have hs' : 9 * R ≤ Growth.Y k := by
    have h : 9 / Growth.Y k * R ≤ 1 := by
      linarith only [htotal,mul_pos hw₁ hE,mul_pos hw₂ (add_pos hR hE)]
    rw [div_mul_eq_mul_div,div_le_iff₀ hy',one_mul] at h
    exact h
  let w := 9 / Growth.Y k + 9 * k 8 / K
  have hw : 0 < w := add_pos hw₁ hw₂
  have test : JointTest k θ c := by
    refine ⟨?_,?_,hθ'.le,ht,hb,?_⟩
    · apply le_of_mul_le_mul_right _ hK
      linarith only [hc,hv]
    · apply le_of_mul_le_mul_right _ hK
      linarith only [congrArg (fun u => θ * u) hc,mul_le_mul_of_nonneg_right ht hK.le,
        congrArg (fun u => k 8 * u) hθ,mul_le_mul_of_nonneg_left h₂ (hk 8).le,
        hs,mul_pos (hk 8) hE,mul_pos (hk 8) hR]
    · linarith only [hc,hK]
  apply global_of_attractor hk hm hE hR y hy
  apply joint_attract hk test hy htot hθ.symm w
  intro S hS x hx
  have hn := hS.nonneg x hx
  have hh : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have h₀ : x 0 ≤ E := by linarith only [hh,hn 1,hn 2,hn 3,hn 5,hn 7]
  have h₆ : x 6 ≤ R := by linarith only [hr,hn 4,hn 5,hn 7]
  have hex := mul_le_mul_of_nonneg_left h₀ (hk 8).le
  constructor
  · linarith only [hs,hex,mul_pos (hk 8) hR,mul_pos (hk 8) hE]
  have hf : 8 * k 8 * β k * x 0 * Growth.Y k ≤
      9 * (k 0 * ratio k * x 0 - k 8 * β k * x 0 * x 6) := by
    have hsub : 9 * x 6 ≤ Growth.Y k := by linarith only [h₆,hs']
    linarith only [congrArg (fun u => x 0 * u) (identities hk).2.2,
      mul_le_mul_of_nonneg_left hsub (mul_nonneg (mul_pos (hk 8) (coeff hk).2.2.1).le (hn 0))]
  have hid : (1 + c) * (4 * (k 8 * x 0) * β k) * 9 =
      w * (8 * k 8 * β k * x 0 * Growth.Y k) := by
    have hw' : w * Growth.Y k * K = 9 * K + 9 * k 8 * Growth.Y k := by
      unfold w
      field_simp
    have hh' : (1+c) * 9 = w * Growth.Y k * 2 := by
      apply mul_right_cancel₀ hK.ne'
      linarith only [hw',hc]
    linarith only [congrArg (fun u => u * (4 * (k 8 * x 0) * β k)) hh']
  rw [potential_drift hk]
  linarith only [hid,mul_le_mul_of_nonneg_left hf hw.le,
    mul_le_mul_of_nonneg_left (potential_upper hk hS hx) (mul_pos hm hw).le,
    mul_lt_mul_of_pos_left htotal hm]


/-- One radius for all relative abundances, all transfer rates and all
growth rates, fixing only the removal rates and the productive supply. -/
theorem common_radius (hk : ∀ i, 0 < k i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ l : Fin 11 → ℝ, (∀ i, 0 < l i) →
      l 8 = k 8 → l 9 = k 9 → l 10 = k 10 →
      l 0 * ratio l = k 0 * ratio k →
      ∀ E R, 0 < E → 0 < R → R + E < ρ → ∀ m, 0 < m → Global l m E R := by
  let w := 9 / Growth.Y k + 9 * k 8 / (k 9 + k 10)
  have hy := Growth.Y_pos hk
  have hw : 0 < w := add_pos (div_pos (by norm_num) hy)
    (div_pos (mul_pos (by norm_num) (hk 8)) (add_pos (hk 9) (hk 10)))
  have ha := mul_pos (hk 0) (coeff hk).1
  have hb := mul_pos (show (0:ℝ) < 2 by norm_num) (hk 8)
  refine ⟨min (1 / w) (k 0 * ratio k / (2 * k 8)),
    lt_min (one_div_pos.mpr hw) (div_pos ha hb),?_⟩
  intro l hl h₈ h₉ h₁₀ he E R hE hR hs
  have hβ : β l = β k := by unfold β; rw [h₉,h₁₀]
  have hid : Growth.Y l = Growth.Y k := by
    have hh := (identities hl).2.2
    rw [h₈,hβ,he] at hh
    apply mul_left_cancel₀ (mul_pos (hk 8) (coeff hk).2.2.1).ne'
    linarith only [hh,(identities hk).2.2]
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  apply small_totals hl hE hR
  · rw [hid,h₈,h₉,h₁₀,mul_comm]
    exact (lt_div_iff₀ hw).mp hs₁
  rw [h₈,he,mul_comm]
  exact ((lt_div_iff₀ hb).mp ((lt_add_of_pos_right R hE).trans hs₂)).le

end LeanTheory.CRN.Design.Critical.Copy.Center
