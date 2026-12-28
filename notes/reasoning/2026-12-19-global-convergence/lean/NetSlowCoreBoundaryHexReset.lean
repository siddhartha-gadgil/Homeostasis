import NetSlowCoreBoundaryHexJump
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open Envelope
namespace Hex

theorem convex (u : Pair) (r : Fin 8) (i : Fin 3) :
    ConvexOn ℝ univ (fun t : ℝ => weight i (u + t • update r u)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b pa pb e
  simp only [weight,Function.comp_apply,path,q_line,smul_eq_mul]
  have n := mul_nonneg (mul_nonneg (mul_nonneg pa pb) (sq_nonneg (x-y)))
    (q_nonneg i (minors (u+update r u)-minors u))
  rw [show b = 1-a by linarith] at n ⊢
  linarith only [n]

theorem patch_le (x : Minor) (w : Column) (hw : w = 0 ∨ w = diffCol x) (i : Fin 3) :
    q i (patch x w) ≤ q 2 x := by
  have b : back (patch x w) (patch x w) = back x x := by simp [patch,back]
  have d : diffCol (patch x w) = diffCol x := by simp [patch,diffCol]
  have p : donorCol (patch x w) = w := by
    ext j; fin_cases j <;> simp [patch,donorCol]
  have n (v : Column) : front (-v) (-v) = front v v := by simp [front]; ring
  have z : front 0 0 = 0 := by simp [front]
  unfold q bil
  rw [b]
  apply add_le_add_right
  fin_cases i <;> simp [col,p,d] <;> rcases hw with h|h <;>
    simp [h,n,z,front_nonneg]

theorem reset_p : Reset weight 3 (Binding.C-Binding.U) := by
  intro u i
  refine ⟨convex u 3 i,2,?_⟩
  change q i (minors (u+update 3 u)) ≤ q 2 (minors u)
  rw [post_p]
  exact patch_le _ _ (.inl rfl) _

theorem reset_r : Reset weight 4 (Binding.C-Binding.U) := by
  intro u i
  refine ⟨convex u 4 i,2,?_⟩
  change q i (minors (u+update 4 u)) ≤ q 2 (minors u)
  rw [post_r]
  exact patch_le _ _ (.inr rfl) _

end Hex
end Rim
#print axioms Rim.Hex.reset_p
#print axioms Rim.Hex.reset_r
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
