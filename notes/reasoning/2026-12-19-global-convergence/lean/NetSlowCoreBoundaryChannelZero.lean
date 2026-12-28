import NetSlowCoreBoundaryChannels
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}

theorem drop {μ : ℂ} {L : Signal →ₗ[ℂ] ℂ} {D : Module.End ℂ V}
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (dz : ∀ t, HasDerivAt z (velocity k m E R (z t)) t)
    (mem : ∀ i, X z i ∈ V) (g : System D) (h : Extreme V μ L) :
    ∀ i, L (X z i) = 0 := by
  have w (i) : W k m E R z i ∈ V := by
    rw [show W k m E R z i = (D ⟨X z i,mem i⟩).val from
      funext fun t => (diffX dz i t).unique (g.diff ⟨X z i,mem i⟩ t)]
    exact Subtype.property _
  have ay : X z 0 * X z 6 ∈ V := by
    have e := eq7 k m E R z
    have q := V.add_mem (w 7) (V.smul_mem ((k 9:ℂ)+↑(k 10)+↑m) (mem 7))
    rw [e] at q
    simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hk 8).ne')] using V.smul_mem ((k 8:ℂ)⁻¹) q
  have pr : X z 3 * X z 4 ∈ V := by
    have e := eq6 k m E R z
    have q := V.add_mem (w 5) (V.smul_mem ((k 6:ℂ)+↑(k 7)+↑m) (mem 5))
    rw [e] at q
    simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hk 5).ne')] using V.smul_mem ((k 5:ℂ)⁻¹) q
  have d (i) := h.deriv _ (mem i) _ (diffX dz i)
  have rs : 0 ≤ (μ+(m:ℂ)).re := by simpa [h.real] using hm
  have im : (μ+(m:ℂ)).im ≠ 0 := by simpa using h.imag
  have b : Phasor.Balance k (μ+↑m)
      (L (X z 0)) (L (X z 1)) (L (X z 2)) (L (X z 3)) (L (X z 4)) (L (X z 5)) (L (X z 6)) (L (X z 7)) := by
    constructor
    · have e := congrArg L (eq0 k m E R z)
      simp only [map_add,map_sub,map_smul,smul_eq_mul,d] at e
      linear_combination -e
    · have e := congrArg L (eq1 k m E R z)
      simp only [map_add,map_sub,map_smul,smul_eq_mul,d,h.constant] at e
      linear_combination e
    · have e := congrArg L (eq2 k m E R z)
      simp only [map_sub,map_smul,smul_eq_mul,d] at e
      rw [Complex.ofReal_add]
      linear_combination e
    · have e := congrArg L (eq3 k m E R z)
      simp only [map_add,map_sub,map_smul,smul_eq_mul,d] at e
      linear_combination -e
    · have e := congrArg L (eq4 k m E R z)
      simp only [map_add,map_sub,map_smul,smul_eq_mul,d,h.constant] at e
      linear_combination -e
    · have e := congrArg L (eq5 k m E R z)
      simp only [map_add,map_sub,map_smul,smul_eq_mul,d,h.constant] at e
      apply mul_left_cancel₀ (show μ+(m:ℂ) ≠ 0 from fun u => im (by rw [u]; rfl))
      linear_combination e
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩ := Phasor.vanish hk rs im b
    (h.pair _ (mem 0) _ (mem 6) ay) (h.pair _ (mem 3) _ (mem 4) pr)
  intro i
  fin_cases i <;> assumption

end Modes
#print axioms Modes.drop
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
