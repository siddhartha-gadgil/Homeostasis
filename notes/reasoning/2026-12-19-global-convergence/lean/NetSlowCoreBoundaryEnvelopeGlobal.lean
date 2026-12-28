import NetSlowCoreBoundaryEnvelopeSplit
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

def contracts (W : ι → Pair → ℝ) (V : Pair → Pair) :=
  ∀ u, freePair u → ∀ i, (∀ j, W j u ≤ W i u) →
    0 < W i u ∧ fderiv ℝ (W i) u (V u) < 0

omit [Fintype ι] in
theorem rectangle {A Y : ℝ} (pa : 0 < A) (py : 0 < Y)
    (t : ∀ a, a = 0 ∨ a = A → ∀ y, y = 0 ∨ y = Y → contracts W (slow k a y))
    {a y : ℝ} (ha : a ∈ Icc 0 A) (hy : y ∈ Icc 0 Y) : contracts W (slow k a y) := by
  intro u hu i mx
  refine ⟨(t 0 (.inl rfl) 0 (.inl rfl) u hu i mx).1,?_⟩
  apply Wide.along (fun l => fderiv ℝ (W i) u (slow k l y u)) pa ha.1 ha.2
  · intro v
    simp only [slow,map_add,map_smul,smul_eq_mul]
    ring
  intro l hl
  apply Wide.along (fun j => fderiv ℝ (W i) u (slow k l j u)) py hy.1 hy.2
  · intro v
    simp only [slow,map_add,map_smul,smul_eq_mul]
    ring
  exact fun j hj => (t l hl j hj u hu i mx).2

variable [Nonempty ι]

theorem transfer_global (par : legal (k,m,E,R)) (h : ∀ i, Weight (W i))
    (p : Reset W 3 (Binding.C-Binding.U)) (r : Reset W 4 (Binding.C-Binding.U))
    (t : ∀ a y, a ∈ Icc 0 (k 8*E) → y ∈ Icc 0 (k 8*ceilingY k E) →
      contracts W (slow k a y)) : safe (k,m,E,R) := by
  apply safe_on_edge (W := fun i => pull k m E R (W i))
    (fun i => (valid (h i)).1) (fun i => (valid (h i)).2.1) (fun i => (valid (h i)).2.2)
  intro q z S _ H u hu
  have c := H.minimal.1.1
  have hx : u.1 ∈ pool E R := ⟨c.nonneg _ hu.1,c.totals _ hu.1⟩
  have e : u.1 0+u.1 1+u.1 2+u.1 3+u.1 5+u.1 7 = E := congrFun hx.2 0
  have nn (i) : 0 ≤ u.1 i := hx.1 i
  have l : u.1 0 ≤ E := by linarith only [e,nn 1,nn 2,nn 3,nn 5,nn 7]
  have b := (par.1 8).le
  refine ⟨fun i => (h i).nonneg _,?_⟩
  intro i mx
  obtain ⟨pos,neg⟩ := t _ _ ⟨mul_nonneg b (nn 0),mul_le_mul_of_nonneg_left l b⟩
    ⟨mul_nonneg b (nn 6),mul_le_mul_of_nonneg_left (Wide.output par c H.stock hu.1).1 b⟩
    _ (free_frame ⟨hx,hu.2⟩ (H.nonzero _ hu.1)) i mx
  refine ⟨pos,?_⟩
  rw [pull_rate (h i)]
  exact (cut h p r par.1 par.2.1 hx (u := frame k m E R u) (i := i) mx).trans_lt neg

end Envelope
end Rim
#print axioms Rim.Envelope.transfer_global
#print axioms Rim.Envelope.rectangle
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
