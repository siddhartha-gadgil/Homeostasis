import NetSlowCoreBoundaryWindowLowInputRelative
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
namespace Window
variable {v u : Species} {d L : ℝ}

namespace LowInput
open Excess Loose Driven
variable {η M H δ a b g n : ℝ}

variable {ε U : ℝ}

def drive (k : Nine.Rates) := input k/(1+k 1/k 0+k 2/(k 3+k 4))
def share (k : Nine.Rates) := k 7/(k 6+k 7)
def fraction (k : Nine.Rates) := (k 4-drive k)/(k 3+k 4)
def donorStock (k : Nine.Rates) (x : Species) :=
  x 3+(1-share k)*x 5+fraction k*x 2-drive k/k 0*(x 0+x 7)+drive k/k 10*(x 4-x 3)

theorem drive_bounds (hk : ∀ i, 0 < k i) :
    0 < drive k ∧ drive k ≤ input k ∧ drive k ≤ k 4 ∧
    fraction k ∈ Icc (0:ℝ) (1-τ k) ∧ share k ∈ Icc (0:ℝ) 1 := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have p := add_pos h3 h4
  have a := div_pos h1 h0
  have b := div_pos h2 p
  have c := div_pos (mul_pos h2 h4) p
  have g : 0 < drive k := div_pos c (by positivity)
  have f : drive k ≤ k 4 := by
    unfold drive input
    rw [div_le_iff₀ (by positivity),← div_mul_eq_mul_div]
    linarith only [h4,mul_pos a h4]
  refine ⟨g,div_le_self c.le (by linarith only [a,b]),f,
    ⟨div_nonneg (sub_nonneg.mpr f) p.le,?_⟩,⟨(div_pos (hk 7) (add_pos (hk 6) (hk 7))).le,?_⟩⟩
  · unfold fraction τ
    rw [le_sub_iff_add_le,← add_div,div_le_iff₀ p]
    linarith
  exact (div_le_one (add_pos (hk 6) (hk 7))).mpr (by linarith [hk 6])

theorem donor_rate (hk : ∀ i, 0 < k i)
    (te : x 0+x 1+x 2+x 3+x 5+x 7 = E) :
    donorStock k (velocity k m E R x) =
      drive k*(E-x 3-x 5)-drive k/k 10*(k 4*x 2-m*R)-share k*k 5*x 3*x 4-m*donorStock k x := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have p := add_pos h3 h4
  have a : drive k/k 0*k 0 = drive k := div_mul_cancel₀ _ h0.ne'
  have b : share k*(k 6+k 7) = k 7 := div_mul_cancel₀ _ (add_pos (hk 6) (hk 7)).ne'
  have f : fraction k*(k 3+k 4) = k 4-drive k := div_mul_cancel₀ _ p.ne'
  have g : drive k/k 0*k 1+drive k = fraction k*k 2 := by
    unfold fraction
    have l : drive k*(1+k 1/k 0+k 2/(k 3+k 4)) = input k :=
      div_mul_cancel₀ _ (by positivity)
    unfold input at l
    field_simp at l ⊢
    linarith only [l]
  have o : drive k/k 10*k 10 = drive k := div_mul_cancel₀ _ (hk 10).ne'
  simp [donorStock,velocity,envz_field]
  linarith only [congrArg (fun t => t*x 7) o,congrArg (fun t => t*x 0) a,congrArg (fun t => t*x 5) b,
    congrArg (fun t => t*x 2) f,congrArg (fun t => t*x 1) g,congrArg (fun t => drive k*t) te]

end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.donor_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
