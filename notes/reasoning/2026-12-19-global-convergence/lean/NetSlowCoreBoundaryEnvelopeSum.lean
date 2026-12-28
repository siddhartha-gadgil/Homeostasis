import NetSlowCoreBoundaryEnvelopePower
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
open Transverse MeasureTheory
open LeanTheory.CRN Matrix Growth.Jacobian
namespace Envelope
variable {ι : Type} [Fintype ι]

def energy (W : ι → Pair → ℝ) (n : ℕ) (u : Pair) := ∑ i, W i u ^ (n+1)

theorem smooth {W : ι → Pair → ℝ} (d : ∀ i, ContDiff ℝ 1 (W i)) (n : ℕ) :
    ContDiff ℝ 1 (energy W n) := by
  unfold energy
  fun_prop (disch := apply d)

theorem energy_rate {W : ι → Pair → ℝ} (d : ∀ i, ContDiff ℝ 1 (W i)) (n : ℕ)
    (u v : Pair) :
    fderiv ℝ (energy W n) u v =
      ∑ i, ((n:ℝ)+1)*W i u ^ n * fderiv ℝ (W i) u v := by
  let y := fun t : ℝ => u + t • v
  have e : y 0 = u := by simp [y]
  have dy : HasDerivAt y v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u)
  have a := ((smooth d n).differentiable one_ne_zero u).hasFDerivAt.comp_hasDerivAt_of_eq
    0 dy e.symm
  apply a.unique
  change HasDerivAt (fun t => ∑ i, W i (y t) ^ (n+1)) _ _
  apply HasDerivAt.fun_sum
  intro i _
  have b := (d i).differentiable one_ne_zero u
  simpa [Function.comp_def,e] using!
    (b.hasFDerivAt.comp_hasDerivAt_of_eq 0 dy e.symm).pow (n+1)

theorem positive [Nonempty ι] {W : ι → Pair → ℝ} {u : Pair} (n : ℕ)
    (nw : ∀ i, 0 ≤ W i u) (hit : ∀ i, (∀ j, W j u ≤ W i u) → 0 < W i u) :
    0 < energy W n u := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image Finset.univ (fun i => W i u) Finset.univ_nonempty
  exact Finset.sum_pos' (fun j _ => pow_nonneg (nw j) _)
    ⟨i,hi,pow_pos (hit i (fun j => h j (Finset.mem_univ _))) _⟩

end Envelope
end Rim
#print axioms Rim.Envelope.energy_rate
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
