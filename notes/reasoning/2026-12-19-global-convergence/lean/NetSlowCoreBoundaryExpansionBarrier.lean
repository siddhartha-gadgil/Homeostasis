import NetSlowCoreBoundaryExpansionGrowth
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
namespace Expansion
open Binding

variable {ι : Type} {W : ι → Pair → ℝ}

theorem active (h : ∀ i, Weight (W i))
    (p : Reset W 3 (C-Binding.U)) (q : Reset W 4 (C-Binding.U))
    (a : Reset W 0 (H-A)) (y : Reset W 6 (H-A))
    {i : ι} (mx : ∀ j, W j (f,v) ≤ W i (f,v)) (pos : 0 < W i (f,v)) :
    0 < fderiv ℝ (W i) (f,v) (both (Binding.linear rates) (f,v)) := by
  have e := expands (h i)
  rw [split_J] at e
  simp only [map_add,map_smul,smul_eq_mul] at e
  have b := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by norm_num [r]) (reset_rate h p mx)
  have c := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ l by norm_num [l]) (reset_rate h q mx)
  linarith only [e,b,c,reset_rate h a mx,reset_rate h y mx,pos]

theorem obstruction [Fintype ι] (weak : ι) (h : ∀ i, Weight (W i))
    (p : Reset W 3 (C-Binding.U)) (q : Reset W 4 (C-Binding.U))
    (a : Reset W 0 (H-A)) (y : Reset W 6 (H-A)) :
    ¬ priority_test W weak (both (Binding.linear rates)) := by
  intro ht
  obtain ⟨⟨i,hi⟩,d⟩ := ht _ free
  obtain ⟨j,_,m⟩ := Finset.exists_max_image Finset.univ (fun j => W j (f,v))
    ⟨i,Finset.mem_univ _⟩
  have mx (s) := m s (Finset.mem_univ _)
  have pos := hi.trans_le (mx i)
  obtain ⟨_,k,n,e⟩ := (d j mx).resolve_left (active h p q a y mx pos).not_gt
  have mk : ∀ s, W s (f,v) ≤ W k (f,v) := fun s => (mx s).trans_eq e.symm
  exact (active h p q a y mk (pos.trans_eq e.symm)).not_gt
    ((d k mk).resolve_right fun b => n b.1)

end Expansion
end Rim
#print axioms Rim.Expansion.obstruction
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
