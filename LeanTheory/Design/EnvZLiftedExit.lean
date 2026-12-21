/-
Copyright (c) 2026 LeanTheory contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanTheory contributors
-/
module

public import LeanTheory.Design.EnvZLiftedFacet

/-! # Stability through rapid dissociation -/

@[expose] public section
noncomputable section
namespace LeanTheory.CRN.Design.Critical.Copy.Center

open Phase Sensor Set Real

variable {k : Fin 11 → ℝ} {m E R : ℝ} {θ U : ℝ} {y : State}

/-- Large productive supply relative to removal association. -/
theorem exit_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (hE : 0 < E) (hR : 0 < R)
    (hs : 32 * k 8 * (R + E) ≤ k 9 + k 10)
    (ho : 32 * k 8 * E * k 10 ≤ m * (k 9 + k 10))
    (ha : 2 * k 8 * R ≤ k 0 * ratio k) : Global k m E R := by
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
  apply joint_attract hk test hy htot hθ.symm (16 * k 8 / K)
  intro S hS x hx
  have hn := hS.nonneg x hx
  have hh : x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E := congrFun (hS.totals x hx) 0
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have h₀ : x 0 ≤ E := by linarith only [hh,hn 1,hn 2,hn 3,hn 5,hn 7]
  have h₆ : x 6 ≤ R := by linarith only [hr,hn 4,hn 5,hn 7]
  have hex := mul_le_mul_of_nonneg_left h₀ (hk 8).le
  constructor
  · linarith only [hs,hex,mul_pos (hk 8) hR,mul_pos (hk 8) hE]
  have hf : 2 * k 8 * β k * x 6 ≤ k 0 * ratio k := by
    have hu : β k ≤ 1 := by
      unfold β
      rw [div_le_iff₀ hK]
      linarith only [hk 9]
    linarith only [ha,mul_le_mul_of_nonneg_left h₆ (hk 8).le,
      mul_le_mul_of_nonneg_left hu (mul_nonneg (hk 8).le (hn 6))]
  have hβ : K * β k = k 10 := mul_div_cancel₀ _ hK.ne'
  have hid : (1 + c) * (4 * (k 8 * x 0) * β k) * K =
      8 * k 8 * x 0 * k 10 + 8 * k 8 * x 0 * (k 0 * ratio k) := by
    linarith only [congrArg (fun u => u * (4 * (k 8 * x 0) * β k)) hc,
      congrArg (fun u => u * (k 8 * x 0)) hβ,
      congrArg (fun u => u * (k 8 * x 0)) (identities hk).2.2]
  apply lt_of_mul_lt_mul_right _ hK.le
  rw [hid,add_mul,mul_right_comm (16 * k 8 / K),div_mul_cancel₀ _ hK.ne',potential_drift hk]
  linarith only [mul_le_mul_of_nonneg_left hf (mul_nonneg (hk 8).le (hn 0)),
    mul_le_mul_of_nonneg_left (potential_upper hk hS hx) (mul_pos hm (hk 8)).le,
    mul_le_mul_of_nonneg_left hs hm.le,ho,mul_le_mul_of_nonneg_right hex (hk 10).le,mul_pos hm hK]

end LeanTheory.CRN.Design.Critical.Copy.Center
