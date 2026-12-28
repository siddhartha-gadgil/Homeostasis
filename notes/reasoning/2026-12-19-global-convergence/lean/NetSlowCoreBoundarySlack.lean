import NetSlowCoreBoundaryCore
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

theorem slack (hk : ∀ i, 0 < k i) (b : Flat.Box k 0 E (Growth.Y k) 1) :
    (k 2+k 3)*b.z = k 2*b.a+k 3*b.w+k 10*b.h := by
  have h₁ := hk 1
  have h₂ := hk 2
  have h₃ := hk 3
  have h₄ := hk 4
  have h₈ := hk 8
  have h₉ := hk 9
  have h₁₀ := hk 10
  have ha : k 1 * ratio k = k 2 * (1 - τ k) := by
    unfold ratio τ
    field_simp
    ring
  have hb : (k 9 + k 10) * β k = k 10 := mul_div_cancel₀ _ (add_pos h₉ h₁₀).ne'
  have ht : (k 3 + k 4) * τ k = k 3 := mul_div_cancel₀ _ (add_pos h₃ h₄).ne'
  have hs : k 8 * β k * Growth.Y k = k 0 * ratio k := by
    unfold β Growth.Y envzACRValue ratio
    field_simp
  obtain ⟨r,t,u,_⟩ := Critical.coeff hk
  have v : 0 < 1 - τ k := sub_pos.mpr ((div_lt_one (add_pos h₃ h₄)).mpr
    (lt_add_of_pos_right _ h₄))
  refine le_antisymm (by simpa using b.free) ?_
  apply le_of_mul_le_mul_left _ v
  linear_combination (ratio k) * b.adp + (ratio k + β k) * b.rem + (τ k) * b.stock +
    (b.z-b.a) * ha - b.h * hb + (b.z-b.w) * ht + b.a * hs

#print axioms slack
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
