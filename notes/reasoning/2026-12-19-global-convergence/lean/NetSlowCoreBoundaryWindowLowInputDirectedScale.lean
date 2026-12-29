import NetSlowCoreBoundaryWindowLowInputAdverse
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

open AllCapture
variable {ε U c : ℝ}

theorem directed_scale (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 < m) (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (hv : v ∈ S) (hu : u ∈ S) (small : 8*v 7 ≤ v 0)
    (slow : 8*SlowCore.speed k E R ≤ m) (eq : M = |u 6-v 6|) :
    ∃ d : ℝ, 0 ≤ d ∧ d*(m*E) = SlowCore.speed k E R*M ∧
      4*(d*(v 0+v 7)) ≤ v 0 ∧ k 8*v 6*(d*(v 0+v 7)) ≤ k 8*v 0*M/8 := by
  have p := speed_pos hk he hr
  have cap (z) (hz : z ∈ S) : 8*z 6 ≤ E := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [six_output hk he hm.le hs hz,mul_le_mul_of_nonneg_right slow he.le,
      mul_nonneg hm.le (hs.nonneg z hz 7)]
  have mn : 0 ≤ M := eq.symm ▸ abs_nonneg _
  have le : M ≤ E := by
    rw [eq,abs_le]
    constructor <;> linarith only [cap u hu,cap v hv,hs.nonneg _ hu 6,hp.1 6,he]
  let d := SlowCore.speed k E R*M/(m*E)
  have dn : 0 ≤ d := div_nonneg (mul_nonneg p.le mn) (mul_pos hm he).le
  have l : d*(m*E) = SlowCore.speed k E R*M := div_mul_cancel₀ _ (mul_pos hm he).ne'
  have de : 8*d*E ≤ M := by
    apply le_of_mul_le_mul_left _ hm
    linarith only [l,mul_le_mul_of_nonneg_right slow mn]
  have dx : d*(v 0+v 7) ≤ 2*d*v 0 := by
    linarith only [mul_le_mul_of_nonneg_left small dn,mul_nonneg dn (hp.1 0).le]
  refine ⟨d,dn,l,?_,?_⟩
  · have b : 8*d ≤ 1 := by
      apply le_of_mul_le_mul_right _ he
      linarith only [de,le]
    linarith only [dx,mul_le_mul_of_nonneg_right b (hp.1 0).le]
  have a : 16*d*v 6 ≤ M := by
    linarith only [de,mul_le_mul_of_nonneg_left (cap v hv) dn,mn]
  linarith only [mul_le_mul_of_nonneg_left dx (mul_pos (hk 8) (hp.1 6)).le,
    mul_le_mul_of_nonneg_left a (mul_pos (hk 8) (hp.1 0)).le]
end LowInput
end Window
end Rim
#print axioms Rim.Window.LowInput.directed_scale
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
