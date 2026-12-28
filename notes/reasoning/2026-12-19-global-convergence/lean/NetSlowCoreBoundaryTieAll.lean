import NetSlowCoreBoundaryTieSafe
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

def priority_test (W : ι → Pair → ℝ) (weak : ι) (V : Pair → Pair) :=
  ∀ u, freePair u → (∃ i, 0 < W i u) ∧ ∀ i, (∀ j, W j u ≤ W i u) →
    fderiv ℝ (W i) u (V u) < 0 ∨
      (i = weak ∧ ∃ j, j ≠ weak ∧ W j u = W i u)

theorem tie_all [Nonempty ι] (weak : ι) (par : legal (k,m,E,R)) (h : ∀ i, Weight (W i))
    (p : Reset W 3 (Binding.C-Binding.U)) (r : Reset W 4 (Binding.C-Binding.U))
    (a : Reset W 0 (Binding.H-Binding.A)) (y : Reset W 6 (Binding.H-Binding.A))
    (t : priority_test W weak (both (Binding.linear k))) : safe (k,m,E,R) := by
  apply guard_global (W := fun i => pull k m E R (W i)) weak
    (fun i => (valid (h i)).1) (fun i => (valid (h i)).2.1) (fun i => (valid (h i)).2.2)
  intro q z S _ H u hu
  have c := H.minimal.1.1
  have hx : u.1 ∈ pool E R := ⟨c.nonneg _ hu.1,c.totals _ hu.1⟩
  obtain ⟨pos,g⟩ := t _ (free_frame ⟨hx,hu.2⟩ (H.nonzero _ hu.1))
  refine ⟨fun i => (h i).nonneg _,pos,?_⟩
  intro i mx
  rcases g i mx with neg|tie
  · left
    rw [pull_rate (h i)]
    apply lt_of_le_of_lt (cut h p r par.1 par.2.1 hx (u := frame k m E R u) (i := i) mx)
    rw [slow,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have n (j) : 0 ≤ k 8*u.1 j := mul_nonneg (par.1 8).le (hx.1 j)
    exact lt_of_le_of_lt (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (n 0) (reset_rate h y (u := frame k m E R u) (i := i) mx)))
      (lt_of_le_of_lt (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos (n 6) (reset_rate h a (u := frame k m E R u) (i := i) mx))) neg)
  exact Or.inr tie

end Envelope
end Rim
#print axioms Rim.Envelope.tie_all
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
