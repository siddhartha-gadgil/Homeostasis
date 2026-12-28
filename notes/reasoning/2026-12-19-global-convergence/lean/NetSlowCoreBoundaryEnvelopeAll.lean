import NetSlowCoreBoundaryEnvelopeGlobal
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

theorem all_totals [Nonempty ι] (par : legal (k,m,E,R)) (h : ∀ i, Weight (W i))
    (p : Reset W 3 (Binding.C-Binding.U)) (r : Reset W 4 (Binding.C-Binding.U))
    (a : Reset W 0 (Binding.H-Binding.A)) (y : Reset W 6 (Binding.H-Binding.A))
    (t : contracts W (both (Binding.linear k))) : safe (k,m,E,R) := by
  apply transfer_global par h p r
  intro l j hl hj u hu i mx
  obtain ⟨pos,neg⟩ := t u hu i mx
  refine ⟨pos,?_⟩
  rw [slow,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact lt_of_le_of_lt (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hl.1 (reset_rate h y mx)))
    (lt_of_le_of_lt (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hj.1 (reset_rate h a mx))) neg)

end Envelope
end Rim
#print axioms Rim.Envelope.all_totals
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
