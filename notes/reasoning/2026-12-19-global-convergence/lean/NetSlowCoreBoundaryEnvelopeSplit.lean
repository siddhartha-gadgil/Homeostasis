import NetSlowCoreBoundaryEnvelopeReset
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
namespace Envelope
variable {ι : Type} [Fintype ι]

variable {W : ι → Pair → ℝ} {F : Pair → ℝ}

open Binding

def slow (k : Nine.Rates) (a y : ℝ) (u : Pair) : Pair :=
  both (Binding.linear k) u + y • impulse 0 (H-A) u + a • impulse 6 (H-A) u

theorem split (k : Nine.Rates) (m E R : ℝ) (x : Species) (u : Pair) :
    both (fderiv ℝ (velocity k m E R) x) u =
    slow k (k 8*x 0) (k 8*x 6) u - m • u +
      (k 5*x 4) • impulse 3 (Binding.C-Binding.U) u + (k 5*x 3) • impulse 4 (Binding.C-Binding.U) u := by
  apply Prod.ext <;>
    simp only [both,slow,jac,impulse,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd] <;> module

def freePair (u : Pair) :=
  tangent u.1 ∧ envzCons u.2 = 0 ∧ ∀ c : ℝ, u.2 ≠ c • u.1

theorem free_frame {u : Pair} (hu : u ∈ liftSet k m E R (pool E R))
    (n : velocity k m E R u.1 ≠ 0) : freePair (frame k m E R u) := by
  refine ⟨⟨?_,n⟩,hu.2.2.1,fun c e => shifted_ne hu.2.1 hu.2.2.2 c (sub_eq_zero.mpr e)⟩
  simp [frame,Projection.velocity_mass,hu.1.2]

omit [Fintype ι] in
theorem cut (h : ∀ i, Weight (W i)) (p : Reset W 3 (Binding.C-Binding.U)) (r : Reset W 4 (Binding.C-Binding.U))
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hx : x ∈ pool E R)
    {u : Pair} {i : ι} (mx : ∀ j, W j u ≤ W i u) :
    fderiv ℝ (W i) u (both (fderiv ℝ (velocity k m E R) x) u) ≤
    fderiv ℝ (W i) u (slow k (k 8*x 0) (k 8*x 6) u) := by
  rw [split,map_add,map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,euler (h i)]
  have n (j) : 0 ≤ k 5*x j := mul_nonneg (hk 5).le (hx.1 j)
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (n 3)
    (reset_rate h r mx))).trans ((add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (n 4) (reset_rate h p mx))).trans
      (sub_le_self _ (mul_nonneg hm (mul_nonneg (by norm_num) ((h i).nonneg _)))))

end Envelope
end Rim
#print axioms Rim.Envelope.cut
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
